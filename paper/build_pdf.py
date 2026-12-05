"""Compile paper/manuscript.tex -> paper/manuscript.pdf via local KaTeX + Playwright Chromium.

Fail-closed guarantees:
- Locates local KaTeX dist via --katex-dir / KATEX_DIR (fallback to verified local path),
  never silently fetching remote CDN assets.
- Serves HTML + KaTeX assets over an ephemeral 127.0.0.1 HTTP server so `.woff2` math fonts
  load reliably in Chromium.
- Verifies 0 `.katex-error` nodes and 0 unrendered TeX/LaTeX delimiters in rendered DOM text.
- Optionally exports PNG page previews outside the repo for visual verification.
"""

from __future__ import annotations

import argparse
import functools
import html
import http.server
import json
import os
from pathlib import Path
import re
import socketserver
import threading

from playwright.sync_api import sync_playwright

REPO_ROOT = Path(__file__).resolve().parent.parent
PAPER_DIR = REPO_ROOT / "paper"
TEX_PATH = PAPER_DIR / "manuscript.tex"
PDF_PATH = PAPER_DIR / "manuscript.pdf"

DEFAULT_LOCAL_KATEX = Path(
    r"C:\Users\JinJerid\.gemini\antigravity\scratch\dialectics_paradigm_decoupling_epub\node_modules\katex\dist"
)

KATEX_MACROS = {
    r"\dec": r"\operatorname{dec}",
    r"\Zpos": r"\mathbb{Z}_{>0}",
    r"\Ttilde": r"\widetilde{T}",
    r"\Acal": r"\mathcal{A}",
    r"\Lcal": r"\mathcal{L}",
    r"\Kcal": r"\mathcal{K}",
    r"\Ltilde": r"\widetilde{\mathcal{L}}",
}


def resolve_katex_dir(cli_dir: str | None) -> Path:
    candidates = [
        cli_dir,
        os.environ.get("KATEX_DIR"),
        str(DEFAULT_LOCAL_KATEX),
    ]
    for cand in candidates:
        if not cand:
            continue
        p = Path(cand)
        if (p / "katex.min.js").exists() and (p / "katex.min.css").exists() and (p / "contrib" / "auto-render.min.js").exists():
            return p
    raise FileNotFoundError(
        "Local KaTeX dist directory not found. Pass --katex-dir or set KATEX_DIR "
        "(expected katex.min.js, katex.min.css, contrib/auto-render.min.js)."
    )


def extract_braced(text: str, start_brace: int) -> tuple[str, int]:
    assert text[start_brace] == "{"
    depth = 0
    i = start_brace
    while i < len(text):
        ch = text[i]
        if ch == "\\" and i + 1 < len(text):
            i += 2
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return text[start_brace + 1 : i], i + 1
        i += 1
    raise ValueError(f"Unclosed brace at offset {start_brace}")


def extract_cmd_arg(text: str, cmd: str) -> str:
    m = re.search(rf"\\{cmd}\s*\{{", text)
    if not m:
        return ""
    val, _ = extract_braced(text, m.end() - 1)
    return val.strip()


def clean_inline_tex(
    text: str,
    labels: dict[str, str],
    cites: dict[str, int],
) -> str:
    """Convert inline TeX text (protecting math spans) into HTML with KaTeX delimiters preserved."""
    # Protect display math \[ ... \] and inline math $ ... $
    math_tokens: list[str] = []

    def stash_math(m: re.Match[str]) -> str:
        raw = m.group(0)
        if raw.startswith(r"\[") and raw.endswith(r"\]"):
            inner = raw[2:-2]
            inner = inner.replace(r"\qedhere", "")
            raw = f"$${inner}$$"
        idx = len(math_tokens)
        math_tokens.append(raw)
        return f"@@MATH{idx}@@"

    s = re.sub(r"\\\[[\s\S]*?\\\]", stash_math, text)
    s = re.sub(r"(?<!\\)\$[^$]+(?<!\\)\$", stash_math, s)

    # Escape HTML special chars outside math
    s = html.escape(s, quote=False)

    # Replace text-mode braces/commands deterministically
    def repl_macro_arg(src: str, macro: str, fmt) -> str:
        out: list[str] = []
        i = 0
        pat = f"\\{macro}"
        while i < len(src):
            idx = src.find(pat, i)
            if idx == -1:
                out.append(src[i:])
                break
            after = idx + len(pat)
            # Ensure whole macro name
            if after < len(src) and src[after].isalpha():
                out.append(src[i:after])
                i = after
                continue
            j = after
            while j < len(src) and src[j].isspace():
                j += 1
            if j < len(src) and src[j] == "{":
                arg, end_pos = extract_braced(src, j)
                out.append(src[i:idx])
                out.append(fmt(arg))
                i = end_pos
            else:
                out.append(src[i:after])
                i = after
        return "".join(out)

    s = repl_macro_arg(s, "textbf", lambda a: f"<strong>{a}</strong>")
    s = repl_macro_arg(s, "emph", lambda a: f"<em>{a}</em>")
    s = repl_macro_arg(s, "textit", lambda a: f"<em>{a}</em>")
    s = repl_macro_arg(s, "texttt", lambda a: f"<code>{a.replace(r'\_', '_')}</code>")
    s = repl_macro_arg(s, "url", lambda a: f'<a href="{a}">{a}</a>')
    # Second pass for nested inline macros (e.g. \textbf{...\texttt{...}})
    s = repl_macro_arg(s, "textbf", lambda a: f"<strong>{a}</strong>")
    s = repl_macro_arg(s, "emph", lambda a: f"<em>{a}</em>")
    s = repl_macro_arg(s, "texttt", lambda a: f"<code>{a.replace(r'\_', '_')}</code>")

    def resolve_ref(key: str) -> str:
        if key not in labels:
            raise KeyError(f"Unresolved LaTeX label in \\ref: {key}")
        return labels[key]

    def resolve_cite(keys: str) -> str:
        nums = []
        for k in [x.strip() for x in keys.split(",") if x.strip()]:
            if k not in cites:
                raise KeyError(f"Unresolved LaTeX citation in \\cite: {k}")
            nums.append(str(cites[k]))
        return "[" + ", ".join(nums) + "]"

    s = repl_macro_arg(s, "ref", resolve_ref)
    s = repl_macro_arg(s, "eqref", lambda k: f"({resolve_ref(k)})")
    s = repl_macro_arg(s, "cite", resolve_cite)

    s = s.replace(r"\_", "_").replace(r"\%", "%").replace(r"\&", "&amp;").replace(r"\#", "#")
    s = s.replace(r"\dots", "&hellip;").replace(r"\ldots", "&hellip;")
    s = s.replace(r"\ ", " ").replace("~", "&nbsp;").replace("---", "&mdash;").replace("--", "&ndash;")
    s = s.replace("``", "&ldquo;").replace("''", "&rdquo;")

    # Unstash math
    for idx, raw in enumerate(math_tokens):
        s = s.replace(f"@@MATH{idx}@@", html.escape(raw, quote=False))
    return s


def render_paragraphs(
    block: str,
    labels: dict[str, str],
    cites: dict[str, int],
    html_blocks: dict[str, str] | None = None,
) -> str:
    parts = re.split(r"\n\s*\n", block.strip())
    html_parts: list[str] = []
    for part in parts:
        p = part.strip()
        if not p:
            continue
        if html_blocks and p in html_blocks:
            html_parts.append(html_blocks[p])
        elif p.startswith("<div") or p.startswith("<ul") or p.startswith("<ol") or p.startswith("<table"):
            html_parts.append(p)
        else:
            rendered = clean_inline_tex(p, labels, cites)
            if html_blocks:
                for token, val in html_blocks.items():
                    rendered = rendered.replace(token, val)
            html_parts.append(f"<p>{rendered}</p>")
    return "\n".join(html_parts)


def convert_lists(
    src: str,
    labels: dict[str, str],
    cites: dict[str, int],
    html_blocks: dict[str, str],
) -> str:
    # Match innermost list (no nested \begin{enumerate|itemize} inside)
    inner_pat = re.compile(
        r"\\begin\{(enumerate|itemize)\}((?:(?!\\begin\{(?:enumerate|itemize)\})[\s\S])*?)\\end\{\1\}"
    )

    def repl_list(m: re.Match[str]) -> str:
        kind = m.group(1)
        inner = m.group(2)
        tag = "ol" if kind == "enumerate" else "ul"
        items = re.split(r"\\item\b", inner)
        li_html = []
        for it in items[1:]:
            it_html = clean_inline_tex(it.strip(), labels, cites)
            for token, val in html_blocks.items():
                it_html = it_html.replace(token, val)
            li_html.append(f"<li>{it_html}</li>")
        token = f"@@HTMLBLOCK{len(html_blocks)}@@"
        html_blocks[token] = f"<{tag}>" + "".join(li_html) + f"</{tag}>"
        return f"\n\n{token}\n\n"

    cur = src
    while True:
        nxt = inner_pat.sub(repl_list, cur)
        if nxt == cur:
            break
        cur = nxt
    return cur


def convert_tables(
    src: str,
    labels: dict[str, str],
    cites: dict[str, int],
    html_blocks: dict[str, str],
) -> str:
    pat_start = re.compile(r"\\begin\{table\}(?:\[[^\]]*\])?")
    out: list[str] = []
    pos = 0
    tab_idx = 0
    while True:
        m = pat_start.search(src, pos)
        if not m:
            out.append(src[pos:])
            break
        end_idx = src.find(r"\end{table}", m.end())
        if end_idx == -1:
            raise ValueError("Unclosed table environment")
        out.append(src[pos : m.start()])
        body = src[m.end() : end_idx]
        tab_idx += 1
        cap = extract_cmd_arg(body, "caption")
        m_tab = re.search(r"\\begin\{tabular\}\s*\{", body)
        if m_tab:
            _, spec_end = extract_braced(body, m_tab.end() - 1)
            tab_end = body.find(r"\end{tabular}", spec_end)
            if tab_end == -1:
                raise ValueError("Unclosed tabular environment")
            tbody = body[spec_end:tab_end]
            tbody = re.sub(r"\\(?:toprule|midrule|bottomrule|hline)", "", tbody)
            rows = [r.strip() for r in tbody.split(r"\\") if r.strip()]
            row_html = []
            for idx, r in enumerate(rows):
                cells = [clean_inline_tex(c.strip(), labels, cites) for c in r.split("&")]
                tag = "th" if idx == 0 else "td"
                row_html.append("<tr>" + "".join(f"<{tag}>{c}</{tag}>" for c in cells) + "</tr>")
            cap_html = (
                f"<caption><span class='tab-num'>Table {tab_idx}:</span> "
                f"{clean_inline_tex(cap, labels, cites)}</caption>"
                if cap
                else ""
            )
            token = f"@@HTMLBLOCK{len(html_blocks)}@@"
            html_blocks[token] = (
                f'<div class="table-wrap"><table>{cap_html}'
                f"<thead>{row_html[0]}</thead><tbody>{''.join(row_html[1:])}</tbody></table></div>"
            )
            out.append(f"\n\n{token}\n\n")
        pos = end_idx + len(r"\end{table}")
    return "".join(out)


def tex_to_html(tex_src: str, katex_base_url: str) -> str:
    title = extract_cmd_arg(tex_src, "title")
    author = extract_cmd_arg(tex_src, "author")
    email = extract_cmd_arg(tex_src, "email")
    date = extract_cmd_arg(tex_src, "date")

    m_doc = re.search(r"\\begin\{document\}([\s\S]*?)\\end\{document\}", tex_src)
    if not m_doc:
        raise ValueError("Missing document environment in manuscript.tex")
    doc = m_doc.group(1)

    # Extract bibliography
    cites: dict[str, int] = {}
    bib_items: list[tuple[int, str]] = []
    m_bib = re.search(r"\\begin\{thebibliography\}\{[^}]*\}([\s\S]*?)\\end\{thebibliography\}", doc)
    if m_bib:
        bib_body = m_bib.group(1)
        doc = doc[: m_bib.start()] + doc[m_bib.end() :]
        parts = re.split(r"\\bibitem\{([^}]+)\}", bib_body)
        idx = 1
        for k in range(1, len(parts), 2):
            key = parts[k].strip()
            entry = parts[k + 1].strip()
            cites[key] = idx
            bib_items.append((idx, entry))
            idx += 1

    # Extract abstract
    m_abs = re.search(r"\\begin\{abstract\}([\s\S]*?)\\end\{abstract\}", doc)
    abstract_tex = m_abs.group(1).strip() if m_abs else ""
    if m_abs:
        doc = doc[: m_abs.start()] + doc[m_abs.end() :]
    doc = doc.replace(r"\maketitle", "").strip()

    # Pass 1: Collect all labels with exact independent per-environment counters
    labels: dict[str, str] = {}
    sec_num = 0
    tab_num = 0
    env_counters = {
        "theorem": 0,
        "lemma": 0,
        "proposition": 4,  # Matches \setcounter{proposition}{4} -> Proposition 5
        "corollary": 0,
        "definition": 0,
        "remark": 0,
    }

    token_pat = re.compile(
        r"\\section\s*\{"
        r"|\\begin\{(theorem|lemma|proposition|corollary|definition|remark)\}(?:\[([^\]]*)\])?"
        r"|\\begin\{table\}(?:\[[^\]]*\])?"
        r"|\\label\{([^}]+)\}"
    )
    last_counter = ""
    for m in token_pat.finditer(doc):
        if m.group(0).startswith(r"\section"):
            sec_num += 1
            last_counter = str(sec_num)
        elif m.group(1) is not None:
            env = m.group(1)
            env_counters[env] += 1
            last_counter = str(env_counters[env])
        elif m.group(0).startswith(r"\begin{table}"):
            tab_num += 1
            last_counter = str(tab_num)
        elif m.group(3) is not None:
            labels[m.group(3).strip()] = last_counter

    # Pass 2: Render structured sections/theorems/tables
    # Strip labels now that we resolved them
    html_blocks: dict[str, str] = {}
    doc = re.sub(r"\\label\{[^}]+\}", "", doc)
    doc = convert_tables(doc, labels, cites, html_blocks)

    env_titles = {
        "theorem": "Theorem",
        "lemma": "Lemma",
        "proposition": "Proposition",
        "corollary": "Corollary",
        "definition": "Definition",
        "remark": "Remark",
        "proof": "Proof",
    }

    sec_counter = 0
    render_env_counters = {
        "theorem": 0,
        "lemma": 0,
        "proposition": 4,
        "corollary": 0,
        "definition": 0,
        "remark": 0,
    }

    # Replace \begin{env}...\end{env} sequentially
    def parse_body(text: str) -> str:
        nonlocal sec_counter
        pos = 0
        chunks: list[str] = []
        pat = re.compile(
            r"\\section\s*\{"
            r"|\\begin\{(theorem|lemma|proposition|corollary|definition|remark|proof)\}(?:\[([^\]]*)\])?"
        )
        while pos < len(text):
            m = pat.search(text, pos)
            if not m:
                tail = convert_lists(text[pos:], labels, cites, html_blocks)
                chunks.append(render_paragraphs(tail, labels, cites, html_blocks))
                break
            if m.start() > pos:
                seg = convert_lists(text[pos : m.start()], labels, cites, html_blocks)
                chunks.append(render_paragraphs(seg, labels, cites, html_blocks))
            if m.group(0).startswith(r"\section"):
                sec_counter += 1
                raw_sec_title, end_sec = extract_braced(text, m.end() - 1)
                sec_title = clean_inline_tex(raw_sec_title, labels, cites)
                chunks.append(f"<h2><span class='sec-num'>{sec_counter}.</span> {sec_title}</h2>")
                pos = end_sec
            else:
                env = m.group(1)
                opt = m.group(2)
                end_tag = f"\\end{{{env}}}"
                end_idx = text.find(end_tag, m.end())
                if end_idx == -1:
                    raise ValueError(f"Unclosed environment {env}")
                inner = text[m.end() : end_idx].strip()
                inner_conv = convert_lists(inner, labels, cites, html_blocks)
                inner_html = render_paragraphs(inner_conv, labels, cites, html_blocks)
                if env == "proof":
                    opt_html = f" ({clean_inline_tex(opt, labels, cites)})" if opt else ""
                    chunks.append(
                        f"<div class='env env-proof'>"
                        f"<span class='env-head env-proof-head'>Proof{opt_html}.</span> "
                        f"{inner_html}"
                        f"<span class='qed'>&#9633;</span></div>"
                    )
                else:
                    render_env_counters[env] += 1
                    num_val = render_env_counters[env]
                    opt_html = f" <span class='env-opt'>({clean_inline_tex(opt, labels, cites)})</span>" if opt else ""
                    italic_cls = "env-italic" if env in ("theorem", "lemma", "proposition", "corollary") else "env-roman"
                    chunks.append(
                        f"<div class='env {italic_cls}'>"
                        f"<span class='env-head'>{env_titles[env]} {num_val}</span>{opt_html}."
                        f"<div class='env-body'>{inner_html}</div></div>"
                    )
                pos = end_idx + len(end_tag)
        return "\n".join(chunks)

    body_html = parse_body(doc)
    abs_html = render_paragraphs(convert_lists(abstract_tex, labels, cites, html_blocks), labels, cites, html_blocks)

    bib_html_items = []
    for num, entry in bib_items:
        bib_html_items.append(f"<li><span class='bib-num'>[{num}]</span> {clean_inline_tex(entry, labels, cites)}</li>")
    bib_html = (
        "<h2>References</h2><ul class='bib-list'>" + "".join(bib_html_items) + "</ul>"
        if bib_html_items
        else ""
    )

    macros_json = json.dumps(KATEX_MACROS)

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<title>{html.escape(title)}</title>
<link rel="stylesheet" href="{katex_base_url}/katex.min.css" />
<style>
  @page {{
    size: letter;
    margin: 0.9in 0.88in 0.92in 0.88in;
  }}
  body {{
    font-family: "Latin Modern Roman", "Computer Modern", "Georgia", "Times New Roman", serif;
    font-size: 10.6pt;
    line-height: 1.52;
    color: #141414;
    margin: 0 auto;
    max-width: 6.74in;
  }}
  header.paper-header {{
    text-align: center;
    margin-bottom: 1.4em;
    border-bottom: 1px solid #d8dde6;
    padding-bottom: 1.0em;
  }}
  h1.paper-title {{
    font-size: 15.5pt;
    line-height: 1.28;
    font-weight: 700;
    margin: 0 0 0.55em 0;
    letter-spacing: 0.01em;
  }}
  .author-line {{
    font-size: 10.5pt;
    font-weight: 600;
    letter-spacing: 0.03em;
    text-transform: uppercase;
  }}
  .meta-line {{
    font-size: 9.2pt;
    color: #4b5563;
    margin-top: 0.2em;
  }}
  .abstract {{
    margin: 1.1em 1.8em 1.5em 1.8em;
    font-size: 9.6pt;
    line-height: 1.46;
    background: #f9fafb;
    border-left: 3px solid #334155;
    padding: 0.75em 1.0em;
  }}
  .abstract-title {{
    font-weight: 700;
    text-transform: uppercase;
    font-size: 8.6pt;
    letter-spacing: 0.06em;
    color: #1e293b;
    margin-bottom: 0.35em;
  }}
  h2 {{
    font-size: 12.2pt;
    font-weight: 700;
    margin: 1.45em 0 0.55em 0;
    color: #0f172a;
    border-bottom: 1px solid #e5e7eb;
    padding-bottom: 0.2em;
    break-after: avoid;
  }}
  p {{
    margin: 0.55em 0;
    text-align: justify;
    hyphens: auto;
  }}
  code {{
    font-family: "Consolas", "DejaVu Sans Mono", monospace;
    font-size: 9.2pt;
    background: #f3f4f6;
    padding: 0.05em 0.25em;
    border-radius: 3px;
  }}
  .env {{
    margin: 0.9em 0;
    padding: 0.55em 0.8em;
    border-left: 2.5px solid #94a3b8;
    background: #fcfcfd;
  }}
  .env-italic .env-body {{
    font-style: italic;
  }}
  .env-italic .env-body .katex, .env-italic .env-body code {{
    font-style: normal;
  }}
  .env-head {{
    font-weight: 700;
    font-style: normal;
    color: #0f172a;
    break-after: avoid;
  }}
  .env-opt {{
    font-weight: 600;
    font-style: normal;
  }}
  .env-proof {{
    background: transparent;
    border-left: none;
    padding: 0.25em 0;
    overflow: hidden;
  }}
  .env-proof-head {{
    font-style: italic;
    font-weight: 600;
  }}
  .qed {{
    float: right;
    font-size: 10pt;
    color: #334155;
  }}
  ol, ul {{
    margin: 0.45em 0 0.6em 1.5em;
    padding: 0;
  }}
  li {{
    margin: 0.32em 0;
    text-align: justify;
  }}
  .table-wrap {{
    margin: 1.1em 0;
    break-inside: avoid;
  }}
  table {{
    width: 100%;
    border-collapse: collapse;
    font-size: 9.0pt;
    line-height: 1.38;
  }}
  caption {{
    font-weight: 600;
    font-size: 9.3pt;
    margin-bottom: 0.45em;
    text-align: left;
    color: #1e293b;
  }}
  th {{
    border-top: 1.5px solid #1e293b;
    border-bottom: 1px solid #475569;
    padding: 0.42em 0.45em;
    text-align: left;
    font-weight: 700;
    background: #f8fafc;
  }}
  td {{
    border-bottom: 1px solid #e2e8f0;
    padding: 0.36em 0.45em;
    vertical-align: top;
  }}
  tr:last-child td {{
    border-bottom: 1.5px solid #1e293b;
  }}
  .bib-list {{
    list-style: none;
    margin-left: 0;
    font-size: 9.3pt;
  }}
  .bib-num {{
    font-weight: 700;
    margin-right: 0.4em;
  }}
  .katex-display {{
    margin: 0.7em 0;
    overflow-x: visible;
  }}
</style>
</head>
<body>
  <header class="paper-header">
    <h1 class="paper-title">{clean_inline_tex(title, labels, cites)}</h1>
    <div class="author-line">{html.escape(author)}</div>
    <div class="meta-line">{html.escape(email)} &middot; {html.escape(date)}</div>
  </header>

  <section class="abstract">
    <div class="abstract-title">Abstract</div>
    {abs_html}
  </section>

  <main>
    {body_html}
    {bib_html}
  </main>

<script src="{katex_base_url}/katex.min.js"></script>
<script src="{katex_base_url}/contrib/auto-render.min.js"></script>
<script>
  window.__katexDone = false;
  document.addEventListener("DOMContentLoaded", function () {{
    renderMathInElement(document.body, {{
      delimiters: [
        {{left: "$$", right: "$$", display: true}},
        {{left: "$", right: "$", display: false}}
      ],
      macros: {macros_json},
      throwOnError: false,
      strict: false
    }});
    window.__katexDone = true;
  }});
</script>
</body>
</html>
"""


class QuietHandler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, format: str, *args) -> None:
        pass


def build_pdf(
    katex_dir: Path,
    preview_dir: Path | None = None,
) -> Path:
    tex_src = TEX_PATH.read_text(encoding="utf-8")

    # Serve a staging dir containing manuscript.html and symlinked/copied katex under /katex
    import tempfile
    import shutil

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        katex_mount = tmp / "katex"
        shutil.copytree(katex_dir, katex_mount)
        html_str = tex_to_html(tex_src, "/katex")
        (tmp / "manuscript.html").write_text(html_str, encoding="utf-8")

        handler = functools.partial(QuietHandler, directory=str(tmp))
        with socketserver.ThreadingTCPServer(("127.0.0.1", 0), handler) as httpd:
            port = httpd.server_address[1]
            t = threading.Thread(target=httpd.serve_forever, daemon=True)
            t.start()
            try:
                url = f"http://127.0.0.1:{port}/manuscript.html"
                with sync_playwright() as p:
                    browser = p.chromium.launch(headless=True)
                    page = browser.new_page(viewport={"width": 1000, "height": 1300})
                    page.goto(url, wait_until="networkidle")
                    page.wait_for_function("() => window.__katexDone === true")
                    page.evaluate("() => document.fonts.ready")

                    # Fail-closed DOM quality checks
                    katex_errors = page.evaluate(
                        "() => Array.from(document.querySelectorAll('.katex-error')).map(e => e.textContent)"
                    )
                    if katex_errors:
                        raise RuntimeError(f"KaTeX reported {len(katex_errors)} math errors: {katex_errors[:5]}")

                    body_text = page.evaluate("() => document.body.innerText")
                    bad_markers = []
                    for pat in (r"\$", r"\\\(", r"\\\[", r"\\ref\b", r"\\eqref\b", r"\\cite\b",
                                r"\\begin\{", r"\\end\{", r"\\texttt\b", r"\\textbf\b", r"\\emph\b",
                                r"\\dots\b", r"\\#", r"</?(?:td|tr|th|ul|ol|li|table|thead|tbody)>", r"@@HTMLBLOCK"):
                        m = re.search(pat, body_text)
                        if m:
                            snippet = body_text[max(0, m.start() - 25) : m.end() + 25]
                            bad_markers.append(f"{pat}: {snippet!r}")
                    if bad_markers:
                        raise RuntimeError(f"Unrendered TeX tokens in body text: {bad_markers}")

                    page.emulate_media(media="print")
                    page.pdf(
                        path=str(PDF_PATH),
                        format="Letter",
                        print_background=True,
                        display_header_footer=True,
                        header_template="<div></div>",
                        footer_template=(
                            "<div style='width:100%;font-size:8.5pt;color:#64748b;"
                            "text-align:center;font-family:serif;'>"
                            "<span class='pageNumber'></span> / <span class='totalPages'></span>"
                            "</div>"
                        ),
                        margin={"top": "0.85in", "bottom": "0.85in", "left": "0.85in", "right": "0.85in"},
                    )

                    if preview_dir is not None:
                        preview_dir.mkdir(parents=True, exist_ok=True)
                        # Also render rendered HTML screenshots at page intervals for fast inspection
                        total_h = page.evaluate("() => document.documentElement.scrollHeight")
                        step = 1150
                        idx = 1
                        y = 0
                        while y < total_h:
                            page.evaluate(f"() => window.scrollTo(0, {y})")
                            page.screenshot(path=str(preview_dir / f"page_{idx:02d}.png"))
                            idx += 1
                            y += step

                    browser.close()
            finally:
                httpd.shutdown()

    return PDF_PATH


def main() -> int:
    parser = argparse.ArgumentParser(description="Build manuscript.pdf from manuscript.tex using local KaTeX.")
    parser.add_argument("--katex-dir", default=None, help="Path to local katex/dist directory.")
    parser.add_argument("--preview-dir", default=None, help="Optional directory to save PNG previews.")
    args = parser.parse_args()

    katex_dir = resolve_katex_dir(args.katex_dir)
    preview_dir = Path(args.preview_dir) if args.preview_dir else None
    out = build_pdf(katex_dir, preview_dir=preview_dir)
    print(f"[build_pdf] Built {out} ({out.stat().st_size:,} bytes) using KaTeX at {katex_dir}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
