# Even-Digit Closure and an Infinite-Tower Basin of Attraction in a Four-Field Sisyphus Digit Transform (`sisyphus-4044-333-lean4`)

[![Verify Lean 4 & Python Suite](https://github.com/Jin-cpu/sisyphus-4044-333-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/Jin-cpu/sisyphus-4044-333-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/github/1485245403.svg)](https://doi.org/10.5281/zenodo.24881396)
![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0%20(zero%20Mathlib)-blue)
![Zero Sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![Axioms](https://img.shields.io/badge/axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen)
![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)

> **Machine-checked Lean 4.36.0 formalization (`105` exported theorems across 4 modules, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only), independent Python verification across `200,000` integers plus `9,999`-digit witnesses, and publication-ready manuscripts (`manuscript.tex` / `manuscript.pdf` / `manuscript_zh.md`) for the four-field Sisyphus digit transform $(E, O, \ell, |O - E|)$.**

---

## 1. Mathematical Overview & Relation to Prior Work

In recreational number theory, Michael W. Ecker's classical **"123" Sisyphus string** (`DENEAT` operator, OEIS [A073053](https://oeis.org/A073053)) concatenates $(E, O, \ell)$—the counts of even digits, odd digits, and total base-$10$ digits—pulling every integer into the unique fixed point `123`. When an integer has no even digits ($E=0$), stripping the leading `'0'` yields $\operatorname{dec}(\ell)\Vert\operatorname{dec}(\ell)$ of even length $2\ell(\ell)$, guaranteeing eventual return to `123`.

Appending the fourth parity-imbalance field $D = |O - E|$ changes the leading-zero bifurcation completely:
- **String version $\widetilde{T}$** (retaining leading `'0'`): logarithmic length contraction collapses every non-empty decimal string onto the unique fixed point and unique limit cycle **`"4044"`** (**Theorem 1**).
- **Integer version $T : \mathbb{Z}_{>0} \to \mathbb{Z}_{>0}$** (stripping leading `'0'`): when $E(n)=0$, stripping `'0'` produces the *triple* concatenation $\operatorname{dec}(\ell)\Vert\operatorname{dec}(\ell)\Vert\operatorname{dec}(\ell)$ of length $3\ell(\ell)$, splitting the dynamics into two disjoint fixed points (**Theorem 2**):
  - **`4044`** (natural density $1$), and
  - **`333`** (natural density $0$, yet spanning an infinite exponential tower of allowed digit lengths).

### Focus Theorems (Theorems 3 & 4) & Phase Transitions (Proposition 5)
1. **Theorem 3 (Even-Digit Closure / Zero False-Positive Theorem):** Any $n \ge 1$ containing at least one even digit ($E(n) \ge 1$) satisfies $E(T^j(n)) \ge 1$ and $\operatorname{dec}(T^j(n)) = \widetilde{T}^j(\operatorname{dec}(n))$ for all $j \ge 0$, stabilizes at `4044`, and can **never** reach `333`.
2. **Theorem 4 (Complete Basin of Attraction of `333`):** $n \ge 1$ converges to `333` if and only if $n$ has only odd digits ($n \in \mathcal{A}$) and $\ell(n) \in \mathcal{L}_{\mathrm{dyn}} = \{L \ge 1 : \forall j \ge 0,\, g^j(L) \in \mathcal{A}\}$ where $g(m) = 3\ell(m)$ (equivalently $\mathcal{L}_{\mathrm{rec}} = \bigsqcup_{r \ge 0} \mathcal{L}_r$). Specifically:
   - Exact finite counts of the first two layers: $|\mathcal{L}_0| = 5$ (`{1,3,5,7,9}`), $|\mathcal{L}_1| = 125$, and $|\mathcal{K}_2| = 41$ allowed lengths for $\mathcal{L}_2$ in $[37, 333]$;
   - **Desert gap:** no length $L$ with $4 \le \ell(L) \le 36$ lies in $\mathcal{L}_{\mathrm{dyn}}$, so beyond the $130$ lengths $\le 999$, the next entry jumps to $L_{2,\min} = (10^{37}-1)/9$;
   - **Infinite non-empty tower:** every $\mathcal{L}_r \neq \varnothing$ ($N_3(d) \ge 5^{d-1} \ge 1$ for all $d \ge 1$);
   - **Exact minimal hitting times:** `0` for `n = 333`, `1` for $\ell(n) = 3$ ($n \neq 333$), `2` for $\ell(n) \in \{1,5,7,9\}$, and `r + 2` (passing through `999` at step `r + 1`) for all $r \ge 1$.
3. **Proposition 5 (First-Slot Permutation Phase Transitions):** Moving $\ell$, $E$, $D$, or $O$ into the first slot produces four distinct regimes: unique `4404` ($\ell$-first), `{4044, 333}` ($E$-first), `4404` + 3-cycle `{2134, 224, 3303}` ($D$-first), and zero fixed points with unique 5-cycle `{444, 333, 3033, 3142, 2240}` ($O$-first).

---

## 2. Repository Structure & Lean 4 Theorem Map

| Path | Contents |
|---|---|
| [`lean/Sisyphus4044/Digits.lean`](lean/Sisyphus4044/Digits.lean) | Decimal digits, round-trip lemmas, `4k < 10^(k-1)`, `makeOddMult3` witnesses |
| [`lean/Sisyphus4044/Core.lean`](lean/Sisyphus4044/Core.lean) | `Ttilde`, `T`, Key Lemma, Theorems 1, 2, 3 (`theorem1_*`, `theorem2_*`, `theorem3_even_digit_closure`) |
| [`lean/Sisyphus4044/Basin333.lean`](lean/Sisyphus4044/Basin333.lean) | `g`, `InL_dyn`, `InL_rec`, `Layer`, Theorem 4 (`theorem4_*`, `L0List_spec`, `L1List_spec`, `K2List_spec`, `L2min_identity`) |
| [`lean/Sisyphus4044/Permutations.lean`](lean/Sisyphus4044/Permutations.lean) | Proposition 5 (`prop5_len_first_unique_4404`, `prop5_diff_first_mixed`, `prop5_odd_first_unique_5cycle`) |
| [`audit/audit_lean.py`](audit/audit_lean.py) | Lexical anti-cheat scan, sequential `lake build`, full `#print axioms` audit, non-vacuity test |
| [`audit/_lean_nonvacuity_test.lean`](audit/_lean_nonvacuity_test.lean) | Concrete positive and negative witnesses without `sorry` or `native_decide` |
| [`audit/verify_4044.py`](audit/verify_4044.py) | Independent Python verifier (`1..200,000`, `N_3(d)`, big-digit witnesses up to `9,999` digits) |
| [`paper/manuscript.tex`](paper/manuscript.tex) | Canonical English `amsart` manuscript |
| [`paper/manuscript.pdf`](paper/manuscript.pdf) | Offline compiled PDF via local KaTeX + Playwright Chromium |
| [`paper/manuscript_zh.md`](paper/manuscript_zh.md) | Synced Chinese companion paper focusing on Theorems 3 & 4 |
| [`paper/build_pdf.py`](paper/build_pdf.py) | Deterministic KaTeX + Playwright PDF compiler with DOM error assertions |
| [`llms.txt`](llms.txt) | Structured machine-readable research & Lean 4 symbol index for AI crawlers/agents |

---

## 3. Verification & Reproducibility

### Lean 4.36.0 Formal Audit (Windows & Linux/macOS)
Requires [`elan`](https://github.com/leanprover/elan) (reads `lean/lean-toolchain`; zero Mathlib downloads needed):
```bash
python audit/audit_lean.py
```
On Windows, `audit/audit_lean.py` automatically wraps every `lean`/`lake` call inside [`lean/safe_lean.py`](lean/safe_lean.py) (Win32 Kernel JobObject hard 2.5 GB memory + timeout guard).

### Independent Python Verification (Pure Python 3 Stdlib)
```bash
python audit/verify_4044.py
```

### Offline PDF Build (Local KaTeX + Playwright Chromium)
```bash
python paper/build_pdf.py --katex-dir /path/to/katex/dist
```

---

## 4. Publishing to GitHub & Minting a Zenodo DOI

1. Create a public GitHub repository (e.g., `Jin-cpu/sisyphus-4044-333-lean4`) and push `main` plus tag `v1.0.0`.
2. Either:
   - Link the repository under **Zenodo → GitHub** and publish GitHub release `v1.0.0` (Zenodo reads `.zenodo.json` and `CITATION.cff` automatically), **or**
   - Upload `dist/sisyphus-4044-333-lean4-v1.0.0.zip` and `paper/manuscript.pdf` directly on Zenodo (`New upload`, type `Software`, MIT license).
3. After Zenodo mints the Concept/Version DOI, update `CITATION.cff` and `README.md` with the minted DOI if desired.

---

## 中文概要

本仓库对原创的四字段“西西弗斯”十进制数字变换 $(E, O, \ell, |O - E|)$（在经典 `123` 黑洞算子 `DENEAT` / OEIS A073053 基础上增加奇偶数字个数差 $|O - E|$）给出了完整的**纯零依赖 Lean 4.36.0 形式化证明**（4 个核心模块共 **105 条导出定理**，零 Mathlib、零 `sorry`、零 `native_decide`，仅依赖 Lean 标准公理）、覆盖 $1\dots 200{,}000$ 及 $9{,}999$ 位大数见证的独立 Python 验证，以及中英文正式手稿（含已编译的 `paper/manuscript.pdf`）：

- **定理 1 & 定理 2（`4044` 与 `333` 双吸引子）**：保留前导零的字符串版 $\widetilde{T}$ 全域收敛到唯一黑洞 `"4044"`；去掉前导零的整数版 $T$ 裂变为两个不动点 **`4044`**（自然密度 $1$）与 **`333`**（自然密度 $0$），且无长度 $\ge 2$ 的极限环。
- **定理 3（偶数字封闭性 / 零误报定理）**：只要正整数含有至少一个偶数字（$E(n)\ge 1$），迭代每一步都保持 $E(T^j(n))\ge 1$ 并最终落入 `4044`，**绝不会**落入 `333`。
- **定理 4（`333` 的完整无穷高塔吸引域）**：刻画 $n \to 333$ 的精确充要条件为全奇数字且位数 $\ell(n) \in \mathcal{L}_{\mathrm{dyn}} = \bigsqcup_{r\ge 0}\mathcal{L}_r$；证明各层非空、精确首层计数（$|\mathcal{L}_0|=5, |\mathcal{L}_1|=125, |\mathcal{K}_2|=41$）、$4\le \ell(L)\le 36$ 沙漠缺口与第 2 层最小位数 $L_{2,\min}=(10^{37}-1)/9$，以及每层的精确最小命中步数。
- **命题 5（首位排列相变分类）**：将 $\ell, E, D, O$ 分别置于首位会产生四种截然不同的吸引子相变（唯一不动点 `4404`、双不动点 `{4044, 333}`、不动点 `4404` + 3-环、以及无不动点 + 唯一 5-环）。
