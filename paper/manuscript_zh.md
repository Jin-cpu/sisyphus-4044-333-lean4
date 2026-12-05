# 四元组西西弗斯数字变换中的偶数字封闭性与 `333` 无穷高塔吸引域

**作者**：Jin-cpu (`48656357az@gmail.com`)  
**日期**：2026-12-06  
**形式化基础**：Lean 4.36.0（零 Mathlib、零 `sorry`、仅标准公理，`105` 条导出定理全通过验证）

---

## 摘要与问题定位

在经典“123 西西弗斯数字黑洞”（Michael W. Ecker 提出，OEIS `A073053`）中，取任意十进制数并拼接其偶数字个数 $E$、奇数字个数 $O$ 与总位数 $\ell$，所有轨迹都收敛至唯一不动点 `123`。当原数为全奇数（$E=0$）时，整数版因去掉前导 `'0'` 而变为 $\operatorname{dec}(\ell)\Vert\operatorname{dec}(\ell)$，位数 $2\ell(\ell)$ 恒为偶数，从而必在下一步重新产生偶数字并被拉回 `123`。

本文在末尾追加奇偶差值项 $D = |O - E|$，考察四元组变换 $(E, O, \ell, D)$：
- **字符串版 $\widetilde{T}$**（保留前导 `'0'` 且计入偶数字）：全局收敛至唯一不动点与唯一极限环 `"4044"`（定理 1）；
- **整数版 $T : \mathbb{Z}^+ \to \mathbb{Z}^+$**（拼接后去掉前导 `'0'`）：全奇分支变为**三重拼接** $\operatorname{dec}(\ell)\Vert\operatorname{dec}(\ell)\Vert\operatorname{dec}(\ell)$，长度 $3\ell(\ell)$ 可以是奇数，从而分裂出主黑洞 `4044`（自然密度 $1$）与寄生黑洞 `333`（自然密度 $0$，定理 2）。

本文重点严格阐述并机器证明该体系最具深度的两个核心命题——**定理 3（偶数字封闭性 / 零误报定理）**与**定理 4（`333` 的完整吸引域与无穷高塔结构）**，同时给出首位排列相变分类（命题 5）。从学科分类上看，本工作属于初等数论与十进制数字动力学（趣味数学方向），其价值在于揭示了去前导零分岔下“零误报奇偶不变量”与“跳过 $10^{36}$ 量级才显现第二层的无穷高塔吸引域”。

---

## 1. 预备引理：奇偶分岔与字符串收缩

对正整数 $n$，记 $\operatorname{dec}(n)$ 为其无前导零十进制数字串（规定 $\operatorname{dec}(0)=\text{"0"}$），$\ell(n)=|\operatorname{dec}(n)|$，$E(n)$ 与 $O(n)$ 分别为偶数字 $\{0,2,4,6,8\}$ 与奇数字 $\{1,3,5,7,9\}$ 的个数，$D(n)=|O(n)-E(n)|$。

**引理 1（对数收缩界）**：对一切整数 $k \ge 2$，有 $4k < 10^{k-1}$。

**引理 2（奇偶分岔过渡引理）**：设 $n \in \mathbb{Z}^+$，$L = \ell(n) \ge 1$。
1. 若 $E(n) \ge 1$，则 $\operatorname{dec}(T(n)) = \widetilde{T}(\operatorname{dec}(n))$ 且 $E(T(n)) \ge 1$。
2. 若 $E(n) = 0$，则 $\operatorname{dec}(T(n)) = \operatorname{dec}(L)\Vert\operatorname{dec}(L)\Vert\operatorname{dec}(L)$，从而 $E(T(n)) = 3E(L)$ 且 $\ell(T(n)) = 3\ell(L)$。

---

## 2. 定理 3：偶数字封闭性（零误报定理）

**定理 3（`Sisyphus4044.theorem3_even_digit_closure`）**：若正整数 $n$ 的十进制表示中至少含有一个偶数字（$E(n) \ge 1$），则：
1. 存在 $k \ge 1$ 使得对一切 $j \ge k$ 都有 $T^j(n) = 4044$；
2. 对一切 $j \ge 0$ 均有 $T^j(n) \neq 333$（永远无法收敛至 `333`）。

**证明要点**：由引理 2(1) 对迭代步数 $j \ge 0$ 作归纳，可知对一切 $j \ge 0$ 均保持
$$E(T^j(n)) \ge 1 \qquad\text{且}\qquad \operatorname{dec}(T^j(n)) = \widetilde{T}^j(\operatorname{dec}(n)).$$
本质原因在于恒等式 $E(m) + O(m) = \ell(m)$ 阻止了三者同为奇数——$E(m), O(m), \ell(m)$ 中至少有一个为非负偶数，其十进制个位必为 $\{0,2,4,6,8\}$ 之一并完整写入 $T(m)$。另一方面，由定理 1（字符串版对任意非空串必有限步稳定于 `"4044"`），存在 $k \ge 1$ 使 $\widetilde{T}^j(\operatorname{dec}(n)) = \text{"4044"}$（$\forall j \ge k$），即 $T^j(n) = 4044$。而每一步均满足 $E(T^j(n)) \ge 1 > 0 = E(333)$，故轨道永不落入 `333`。$\square$

---

## 3. 定理 4：`333` 的完整吸引域与无穷高塔

记全奇数字正整数集合与长度迭代映射为
$$\mathcal{A} = \{m \in \mathbb{Z}^+ : E(m) = 0\},\qquad g(m) = 3\ell(m)\quad (m \in \mathbb{Z}^+).$$
定义累积长度族 $\{\widetilde{\mathcal{L}}_r\}_{r \ge 0}$ 与两两不交的层族 $\{\mathcal{L}_r\}_{r \ge 0}$：
$$\widetilde{\mathcal{L}}_0 = \{3\},\qquad \widetilde{\mathcal{L}}_{r+1} = \{L \in \mathcal{A} : g(L) \in \widetilde{\mathcal{L}}_r\},\qquad \mathcal{L}_{\mathrm{rec}} = \bigcup_{r=0}^{\infty}\widetilde{\mathcal{L}}_r;$$
$$\mathcal{L}_0 = \{1,3,5,7,9\},\qquad \mathcal{L}_1 = \{L \in \mathcal{A} : \ell(L) = 3\},\qquad \mathcal{L}_{r+2} = \{L \in \mathcal{A} : g(L) \in \mathcal{L}_{r+1}\}\ (r \ge 0).$$

**定理 4（`333` 的完整吸引域刻画）**：对任意 $n \in \mathbb{Z}^+$，下列命题成立：
1. **动力学充要条件（`theorem4_basin333_dynamical`）**：$\exists k \ge 0$ 使 $T^k(n) = 333$，当且仅当
   $$n \in \mathcal{A} \quad\text{且}\quad \ell(n) \in \mathcal{L}_{\mathrm{dyn}} := \{L \in \mathbb{Z}^+ : \forall j \ge 0,\ g^j(L) \in \mathcal{A}\}.$$
   （注意必须包含 $j = 0$：因 $g(2) = 3 \in \mathcal{A}$ 但 $2 \notin \mathcal{A}$，对应的 $n=11$ 有 $T(11)=222 \to \dots \to 4044$。）
2. **递归塔等价与不交分解（`theorem4_length_set_equiv`、`theorem4_layer_decomposition`）**：
   $$\mathcal{L}_{\mathrm{dyn}} = \mathcal{L}_{\mathrm{rec}} = \bigsqcup_{r=0}^{\infty} \mathcal{L}_r.$$
3. **低层精确计数（`theorem4_L0_L1_K2_counts`）**：
   - $|\mathcal{L}_0| = 5$；
   - $|\mathcal{L}_1| = 5^3 = 125$；
   - 第 $2$ 层允许的位数集合 $\mathcal{K}_2 = \{L/3 : L \in \mathcal{L}_1,\ 3 \mid L\}$ 恰有 $|\mathcal{K}_2| = 41$ 个元素，最小为 $37 = 111/3$，最大为 $333 = 999/3$。
4. **荒漠断层与最小第 $2$ 层门槛（`theorem4_desert_gap`、`theorem4_min_layer2`）**：在 $4 \le \ell(L) \le 36$ 范围内不存在任何 $\mathcal{L}_{\mathrm{dyn}}$ 元素（因为 $12 \le g(L) \le 99$ 时必有 $g^2(L)=6\notin\mathcal{A}$，而 $100 \le g(L) \le 108$ 十位必含 `'0'`）。除前两层共 $130$ 个小长度（均 $\le 999$）外，下一个最小允许长度是 $37$ 个 `1`：
   $$L_{2,\min} = \underbrace{11\cdots 1}_{37\text{ 个 }1} = \frac{10^{37}-1}{9} \in \mathcal{L}_2.$$
5. **无穷多非空层（`theorem4_layer_nonempty`、`theorem4_basin333_infinite_tower`）**：对任意位数 $d \ge 1$，满足 $3 \mid x$ 的 $d$ 位全奇正整数共有
   $$N_3(d) = \frac{5^d + (-1)^d(\omega^d + \omega^{2d})}{3} \ge 5^{d-1} \ge 1\qquad (\omega = e^{2\pi i/3}),$$
   可由 $d-1$ 个 `'1'` 拼接末位 `'3'`、`'5'` 或 `'1'` 显式构造。因此对所有 $r \ge 0$ 均有 $\mathcal{L}_r \neq \varnothing$，`333` 的吸引域跨越高塔式的无穷多指数层级，但在 $\mathbb{Z}^+$ 中自然密度为 $0$。
6. **精确首次击中步数（`theorem4_exact_hitting_time_*`）**：设 $n \in \mathcal{A}$ 且 $\ell(n) \in \mathcal{L}_r$：
   - 若 $n = 333$，则 $0$ 步已在不动点（最小正周期步数为 $1$）；
   - 若 $r = 0$ 且 $\ell(n) = 3$（$n \neq 333$），则 $T(n) = 333$（最小正击中步数为 $1$）；
   - 若 $r = 0$ 且 $\ell(n) \in \{1, 5, 7, 9\}$，则 $T(n) \neq 333$ 且 $T^2(n) = 333$（精确击中步数为 $2$）；
   - 若 $r \ge 1$，则 $T^{r+1}(n) = 999$、$T^{r+2}(n) = 333$ 且对一切 $0 \le k < r + 2$ 有 $T^k(n) \neq 333$（精确击中步数为 $r+2$）。

---

## 4. 首位排列相变（命题 5）与 Lean 4 形式化索引

| 首位统计量 | 拼接顺序 | 触发去前导零条件 | 全局吸引子结构 | Lean 4 对应定理 |
| :--- | :--- | :--- | :--- | :--- |
| $\ell$ | $(\ell, E, O, D)$ | 永不触发 | 唯一不动点 `4404` | `prop5_len_first_unique_4404` |
| $E$ | $(E, O, \ell, D)$ | 全奇数（$E=0$） | 双不动点 `4044` 与 `333` | `theorem2_dual_attractors` |
| $D$ | $(D, E, O, \ell)$ | 奇偶相等（$E=O$） | `4404` $+$ 3-周期环 `{2134, 224, 3303}` | `prop5_diff_first_mixed` |
| $O$ | $(O, E, \ell, D)$ | 全偶数（$O=0$） | 无不动点；唯一 5-周期环 `{444,333,3033,3142,2240}` | `prop5_odd_first_unique_5cycle` |

全部定理（含定理 1–4 与命题 5）已用纯 Lean 4.36.0 形式化在 `lean/Sisyphus4044/`（`Digits.lean`、`Core.lean`、`Basin333.lean`、`Permutations.lean`），并通过 `audit/audit_lean.py` 全量公理审计与 `audit/verify_4044.py` 对 $1 \le n \le 200{,}000$ 及大数构造的独立穷举验证。
