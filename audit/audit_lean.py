"""Cross-platform Lean 4 Formal Verification Auditor for Sisyphus4044.

Checks:
1. Comment/string-aware lexical scan of all `lean/**/*.lean` (excluding `.lake/`)
   for banned escape hatches (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
   `implemented_by`, `extern`, `partial def`, `ofReduceBool`, `trustCompiler`,
   `dbg_trace`, `warningAsError false`, `linter.*`, `maxRecDepth`, `maxHeartbeats`).
2. Sequential module compilation (`lake build`) inside Windows Win32 JobObject guard
   (`safe_lean.py` with 2.5 GB hard cap) on Windows, or standard `subprocess` on POSIX.
3. `#print axioms` audit across ALL exported theorems in `Sisyphus4044.*`, verifying
   that all headline theorems are audited and ONLY `{propext, Classical.choice, Quot.sound}`
   (or empty) appear.
4. Non-vacuity and negative-witness compilation of `audit/_lean_nonvacuity_test.lean`.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
SAFE_LEAN = LEAN_DIR / "safe_lean.py"
AUDIT_DIR = REPO_ROOT / "audit"
NONVACUITY_FILE = AUDIT_DIR / "_lean_nonvacuity_test.lean"
AXIOM_AUDIT_FILE = AUDIT_DIR / "_lean_axiom_audit.lean"

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

REQUIRED_HEADLINE_THEOREMS = (
    "Sisyphus4044.theorem1_string_attractor",
    "Sisyphus4044.theorem1_unique_limit_cycle",
    "Sisyphus4044.theorem1_unique_fixed_point",
    "Sisyphus4044.lemma_even_invariant",
    "Sisyphus4044.lemma_all_odd_step",
    "Sisyphus4044.theorem3_even_digit_closure",
    "Sisyphus4044.theorem2_dual_attractors",
    "Sisyphus4044.theorem2_no_cycle_ge_two",
    "Sisyphus4044.converges_333_iff_orbit_all_odd",
    "Sisyphus4044.theorem4_basin333_dynamical",
    "Sisyphus4044.theorem4_length_set_equiv",
    "Sisyphus4044.theorem4_basin333_recursive",
    "Sisyphus4044.theorem4_layer_decomposition",
    "Sisyphus4044.theorem4_layer_nonempty",
    "Sisyphus4044.theorem4_basin333_infinite_tower",
    "Sisyphus4044.L0List_spec",
    "Sisyphus4044.L1List_spec",
    "Sisyphus4044.K2List_spec",
    "Sisyphus4044.theorem4_L0_L1_K2_counts",
    "Sisyphus4044.theorem4_desert_gap",
    "Sisyphus4044.L2min_identity",
    "Sisyphus4044.theorem4_min_layer2",
    "Sisyphus4044.theorem4_exact_hitting_time_len3",
    "Sisyphus4044.theorem4_exact_hitting_time_layer0_non3",
    "Sisyphus4044.theorem4_exact_hitting_time_ge_one",
    "Sisyphus4044.prop5_len_first_unique_4404",
    "Sisyphus4044.prop5_diff_first_mixed",
    "Sisyphus4044.prop5_odd_first_unique_5cycle",
)

BANNED_PATTERNS: tuple[tuple[str, str], ...] = (
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\baxiom\b", "axiom"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"@\[.*extern", "extern attribute"),
    (r"\bpartial\s+def\b", "partial def"),
    (r"\bofReduceBool\b", "Lean.ofReduceBool"),
    (r"\btrustCompiler\b", "Lean.trustCompiler"),
    (r"\bdbg_trace\b", "dbg_trace"),
    (r"\bset_option\s+warningAsError\s+false\b", "weakened warningAsError"),
    (r"\bset_option\s+linter\.", "disabled linter"),
    (r"\bmaxRecDepth\b", "maxRecDepth"),
    (r"\bmaxHeartbeats\b", "maxHeartbeats"),
)

MODULES_BUILD_ORDER = (
    "Sisyphus4044.Digits",
    "Sisyphus4044.Core",
    "Sisyphus4044.Basin333",
    "Sisyphus4044.Permutations",
    "Sisyphus4044",
)


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean nested block comments, line comments, and string literals while keeping line numbers."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append("\n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def run_lean_cmd(cmd: list[str], *, max_mb: int = 2560, timeout: int = 180) -> subprocess.CompletedProcess[str]:
    if sys.platform == "win32":
        if not SAFE_LEAN.exists():
            raise RuntimeError(f"Missing Windows JobObject wrapper: {SAFE_LEAN}")
        full_cmd = [
            sys.executable, str(SAFE_LEAN),
            "--max-mb", str(max_mb), "--timeout", str(timeout), "--",
        ] + cmd
        return subprocess.run(
            full_cmd, cwd=str(LEAN_DIR), capture_output=True, text=True, encoding="utf-8", errors="replace"
        )
    return subprocess.run(
        cmd, cwd=str(LEAN_DIR), capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout
    )


def discover_lean_files() -> list[Path]:
    files: list[Path] = []
    for p in sorted(LEAN_DIR.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        files.append(p)
    return files


def extract_exported_theorems(path: Path) -> list[str]:
    code = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
    ns_stack: list[str] = []
    theorems: list[str] = []
    for raw_line in code.splitlines():
        line = raw_line.strip()
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.']+)\s*$", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^end\s+([A-Za-z0-9_.']+)\s*$", line)
        if m_end:
            if ns_stack and ns_stack[-1] == m_end.group(1):
                ns_stack.pop()
            continue
        m_thm = re.match(r"^(?:@\[.*?\]\s*)*(?:theorem|lemma)\s+([A-Za-z0-9_.']+)", line)
        if m_thm:
            name = m_thm.group(1)
            prefix = ".".join(ns_stack)
            theorems.append(f"{prefix}.{name}" if prefix else name)
    return theorems


def scan_banned_tokens(files: list[Path]) -> list[str]:
    hits: list[str] = []
    for path in files:
        cleaned = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
        for pat, label in BANNED_PATTERNS:
            for m in re.finditer(pat, cleaned):
                line_no = cleaned[: m.start()].count("\n") + 1
                hits.append(f"{path.relative_to(REPO_ROOT)}:{line_no}: banned token `{label}`")
    return hits


def check_axioms(theorems: list[str]) -> list[str]:
    lines = ["import Sisyphus4044", ""]
    for thm in theorems:
        lines.append(f"#print axioms {thm}")
    AXIOM_AUDIT_FILE.write_text("\n".join(lines) + "\n", encoding="utf-8")
    try:
        res = run_lean_cmd(["lake", "env", "lean", str(AXIOM_AUDIT_FILE)])
        if res.returncode != 0:
            return [f"Axiom audit failed (rc={res.returncode}):\n{res.stdout}\n{res.stderr}"]
        errors: list[str] = []
        current_thm: str | None = None
        audited: set[str] = set()
        for line in (res.stdout + "\n" + res.stderr).splitlines():
            m_no = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
            if m_no:
                audited.add(m_no.group(1))
                current_thm = None
                continue
            m_dep = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]$", line.strip())
            if m_dep:
                thm_name = m_dep.group(1)
                audited.add(thm_name)
                axioms = {ax.strip() for ax in m_dep.group(2).split(",") if ax.strip()}
                bad = axioms - ALLOWED_AXIOMS
                if bad:
                    errors.append(f"Theorem `{thm_name}` uses disallowed axioms: {sorted(bad)}")
                current_thm = None
                continue
            if "error:" in line.lower():
                errors.append(f"Lean output error: {line}")
        missing = sorted(set(theorems) - audited)
        if missing:
            errors.append(f"Theorems missing from axiom audit output: {missing}")
        return errors
    finally:
        if AXIOM_AUDIT_FILE.exists():
            AXIOM_AUDIT_FILE.unlink()


def main() -> int:
    parser = argparse.ArgumentParser(description="Audit Sisyphus4044 Lean 4 formalization.")
    parser.add_argument("--skip-build", action="store_true", help="Skip sequential lake build step.")
    args = parser.parse_args()

    lean_files = discover_lean_files()
    all_scan_files = lean_files + ([NONVACUITY_FILE] if NONVACUITY_FILE.exists() else [])
    print(f"[audit_lean] Scanning {len(all_scan_files)} Lean files for banned escape hatches...")
    banned = scan_banned_tokens(all_scan_files)
    if banned:
        print("\n".join(banned), file=sys.stderr)
        return 1
    print("[audit_lean] Lexical anti-cheat scan PASSED (0 banned tokens).")

    if not args.skip_build:
        for mod in MODULES_BUILD_ORDER:
            print(f"[audit_lean] Building {mod}...")
            res = run_lean_cmd(["lake", "build", mod])
            if res.returncode != 0:
                print(res.stdout, file=sys.stderr)
                print(res.stderr, file=sys.stderr)
                return res.returncode

    exported: list[str] = []
    for p in lean_files:
        exported.extend(extract_exported_theorems(p))

    missing_required = sorted(set(REQUIRED_HEADLINE_THEOREMS) - set(exported))
    if missing_required:
        print(f"[audit_lean] ERROR: Missing headline theorems: {missing_required}", file=sys.stderr)
        return 1

    print(f"[audit_lean] Auditing axioms for all {len(exported)} exported theorems...")
    ax_errors = check_axioms(exported)
    if ax_errors:
        print("\n".join(ax_errors), file=sys.stderr)
        return 1
    print(f"[audit_lean] Axiom audit PASSED ({len(exported)}/{len(exported)} theorems standard-axioms-only).")

    if not NONVACUITY_FILE.exists():
        print(f"[audit_lean] ERROR: Missing non-vacuity file: {NONVACUITY_FILE}", file=sys.stderr)
        return 1
    print(f"[audit_lean] Compiling {NONVACUITY_FILE.relative_to(REPO_ROOT)}...")
    nv_res = run_lean_cmd(["lake", "env", "lean", str(NONVACUITY_FILE)])
    if nv_res.returncode != 0 or "warning:" in (nv_res.stdout + nv_res.stderr).lower():
        print(nv_res.stdout, file=sys.stderr)
        print(nv_res.stderr, file=sys.stderr)
        print("[audit_lean] ERROR: Non-vacuity witness suite failed or emitted warnings.", file=sys.stderr)
        return 1
    print("[audit_lean] Non-vacuity witness suite PASSED (0 errors, 0 warnings).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
