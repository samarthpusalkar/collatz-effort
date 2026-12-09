# 24. Height-Slice Local-Scale Complexity, Multi-Valley Amplification, the Complexity–Discrepancy Uncertainty Principle & Unbounded-Alphabet Syracuse Complexity

[Monograph 23](23-symbolic-complexity-and-global-delocalization.md) established the **critical linear factor-complexity slope $\alpha_* = \frac{\ln 3}{\ln(3/2)} \approx 2.709511$** for arbitrary unbounded-$m$ positive integer Collatz cycles (`IsPrimitiveMinCycle tMin S`, `2 ≤ tMin`), ruling out all binary words with $p_w(L) \le \frac{27}{10} L + 200{,}000{,}000$, forcing macroscopic Christoffel delocalization $W > \frac{4}{7} K$ ($> 41.17\text{B}$ steps) and global unlocalized Hamming distance $d_{\mathrm{Ham}} > 300{,}000$, pushing the dynamic range past $2 t_{\min} + 8{,}000{,}000$, and proving exact rotated Stern–Brocot determinants across all rotations.

Yet Monograph 23 still left **four striking symbolic-dynamical questions** open:

1. **The Macroscopic-Scale Wall:** Theorem 23.1 only applied at the **macroscopic** subword length $L \approx 0.37 S \approx 42.2$ billion. Could a cycle exhibit low binary complexity at a **microscopic** length scale (say $L = 200{,}000$ or $L = 1.5 \times 10^7$, less than $0.02\%$ of $S$) before its complexity explodes at larger lengths?
2. **The Single-Valley $\alpha_* \approx 2.7095$ Slope Wall:** Could **4-IETs** ($3 L + 1$), **5-IETs** ($4 L + 1$), or **6-IETs** ($5 L + 1$) survive simply because their slope exceeds $\alpha_* = 2.709511$?
3. **The Higher-$k$-IET & Polynomial-Complexity Wall:** What can be proved for **arbitrary $k$-IETs** ($p_w(L) \le (k - 1) L + 1$ for ANY $k \ge 4$, e.g., 100-IETs), **automatic / morphic words**, and **polynomial-complexity words** $p_w(L) \le C L^d$ (such as quadratic $p_w(L) \le L^2$ for 3D billiard words)?
4. **The Binary-Alphabet Wall:** Does the critical slope $\alpha_* \approx 2.7095$ still govern the **unbounded-alphabet Syracuse exponent word** $e = (e_0, e_1, \dots, e_{K-1}) \in (\mathbb{N}^+)^K$ directly, even when $e_j = \nu_2(3 x_j + 1)$ takes arbitrarily many distinct values?

This monograph resolves **all four questions** via **low-altitude height-slice pigeonhole** ($A_H = \{r < S : T^r(t_{\min}) \le 2^H(t_{\min} + 1)\}$) and **discrepancy-controlled collision rigidity** — proving **four new cross-domain theorems** in pure Lean 4 (zero `sorry`, zero `native_decide`, zero custom axioms, zero Mathlib), again requiring **NO** $\gcd(K, S) = 1$ and **ONLY one-sided `LMN1995_GeneralBound`**:

1. **Theorem 24.1 (Universal Height-Slice Local-Scale Complexity Law):**
   - **100% Unconditional:** For EVERY primitive cycle and EVERY height $H \ge 1$, either the entire cycle stays $\le 2^H(t_{\min} + 1)$ or $|A_H| > \frac{306}{113} H \approx 2.70796 H$. Hence for EVERY length $L$ with $2^H(t_{\min} + 1) \le 2^L$, if $p_w(L) < S$ then **$113 \cdot p_w(L) > 306 \cdot H$**!
   - **Barina $2^{68}$ + One-Sided LMN:** At **EVERY SINGLE MICROSCOPIC SCALE $L$** with $341 \cdot E(K) \le L < \frac{10}{27} S$ (starting at just **$L = 14{,}016{,}464$** — **$0.0123\%$** of $S$!), NO primitive cycle has $p_w(L) \le \frac{27}{10} L$ (zero offset!); and at EVERY scale $4 \cdot E(K) \le L < S/2$ (starting at just **$L = 164{,}416$** — **$0.000144\%$** of $S$!), NO primitive cycle has $p_w(L) \le 2 L$!

2. **Theorem 24.2 (Multi-Valley Complexity Amplification Law — Shattering $\alpha_* \approx 2.7095$ by a Factor of $V$!):**
   - **100% Unconditional:** If a primitive cycle makes $V \ge 1$ separated valley-peak excursions dropping below $2^{H_0}(t_{\min} + 1)$ and rising above $2^H(t_{\min} + 1)$ ($H_0 < H$), then the $V$ disjoint climb-and-descent segments inside $A_H$ force:
     $$113 \cdot p_w(L) \;>\; 306 \cdot V \cdot (H - H_0) \qquad \big(2^H(t_{\min} + 1) \le 2^L\big).$$
   - **Barina $2^{68}$ + One-Sided LMN:** Just **$V \ge 2$ deep valleys** multiply the complexity slope to **$> 5.4159$**, IMMEDIATELY ruling out **ALL 4-IETs ($3L + 1$), ALL 5-IETs ($4L + 1$), and ALL 6-IETs ($5L + 1$)** with $\ge 2$ separated deep valleys!

3. **Theorem 24.3 (Universal Complexity–Discrepancy Uncertainty Principle — ALL $k$-IETs & ALL Polynomial-Complexity Cycles $p_w(L) \le C L^d$!):**
   - **100% Unconditional:** If a cycle has staircase oscillation at most $\Delta$ (`∀ q ≤ t < K, ⌊t S / K⌋ - ⌊q S / K⌋ ≤ (a_t - a_q) + Δ`), then EVERY compressed iterate (odd AND even!) obeys $T^r(t_{\min}) < 2^{\Delta + 2}(t_{\min} + K)$, forcing for EVERY $L$:
     $$p_w(L) < S \quad \Longrightarrow \quad 2^L \;<\; 2^{\Delta + 2} \cdot (t_{\min} + K).$$
   - **Barina $2^{68}$ + One-Sided LMN:**
     - **ANY $(d+1)$-IET** ($p_w(L) \le d L + 1$, arbitrary $d \ge 1$): forces linear-in-$S$ staircase oscillation $\Delta > \frac{S - 2}{d} - E(K) - 3$ (**$\Delta > 38{,}069{,}400{,}000$** for ANY 4-IET — over **$90.3\%$** of the absolute physical ceiling $S - K$! — and **$\Delta > 1{,}153{,}500{,}000$** for ANY 100-IET!).
     - **ANY Quadratic-Complexity Cycle** ($p_w(L) \le L^2$, e.g., 3D billiard / non-primitive morphic words): forces **$\Delta > 296{,}000$** across ALL $K$ up to $\infty$ ($\Omega(\sqrt{K})$ asymptotically!) AND — using **Barina $2^{68}$ ALONE (ZERO LMN!)** — forces a colossal cycle maximum **$M_{\mathrm{all}} > 2^{337{,}947} > 10^{101{,}732}$** (over **101,732 decimal digits**!).

4. **Theorem 24.4 (Universal Unbounded-Alphabet Syracuse Local-Scale Complexity Law):**
   - **100% Unconditional:** Even when the Syracuse exponents $e_j = \nu_2(3 x_j + 1) \in \mathbb{N}^+$ range over an **arbitrary unbounded alphabet**, for EVERY $H \ge 1$ and $R \ge 1$ with $2^H(t_{\min} + 1) \le 2 \cdot 3^R$: if $p_{\mathrm{Syr}}(R) < K$ then **$113 \cdot p_{\mathrm{Syr}}(R) > 193 \cdot H$**!
   - **Barina $2^{68}$ + One-Sided LMN:** Using $2^{19} < 3^{12}$ gives slope $\frac{193 \cdot 19}{113 \cdot 12} = \frac{3667}{1356} \approx 2.70428 > 2.70$, ruling out **$p_{\mathrm{Syr}}(R) \le \frac{27}{10} R$** at **EVERY** microscopic scale $R \ge 400 E(K) + 400$ (starting at just **$R = 16{,}442{,}000$** — **$0.0228\%$** of $K$!) AND ruling out **$p_{\mathrm{Syr}}(R) \le \frac{27}{10} R + 100{,}000{,}000$** globally!

Every theorem below is formally verified in pure Lean 4 in [`lean/CollatzResearch/Doc24HeightSliceComplexityAndUncertainty.lean`](../lean/CollatzResearch/Doc24HeightSliceComplexityAndUncertainty.lean) (1,781 lines, 10 newly audited public theorems in [`AxiomAudit.lean`](../lean/CollatzResearch/AxiomAudit.lean)) and independently reproduced in [`src/collatz_research/phase_dynamics.py`](../src/collatz_research/phase_dynamics.py).

---

## 1. Exact Compressed Growth/Decay Laws & Low-Altitude Height Slices

The engine behind Theorems 24.1 and 24.2 consists of two **100% unconditional, exact pure-$\mathbb{N}$** bounds along any $r$ steps of the compressed Collatz map $T = \mathrm{collatzShort}$:

1. **Exact Growth Ceiling (`collatzShort_iter_growth_exact`):** Since $2(T(x) + 1) \le 3(x + 1)$ for all $x \in \mathbb{N}$, induction yields:
   $$2^r \cdot \big(T^r(x) + 1\big) \;\le\; 3^r \cdot (x + 1) \qquad (\forall\, r, x \in \mathbb{N}).$$
2. **Exact Decay Floor (`collatzShort_iter_decay_exact`):** Since $x \le 2 T(x)$ for all $x \in \mathbb{N}$, induction yields:
   $$x \;\le\; 2^d \cdot T^d(x) \qquad (\forall\, d, x \in \mathbb{N}).$$

### The Single-Excursion Slice Count

Suppose on any sub-interval $[u, v)$ containing a peak $p \in (u, v)$, the orbit starts and ends below altitude $2^{H_0}(t_{\min} + 1)$ while rising strictly above $2^H(t_{\min} + 1)$ at step $p$ ($H_0 < H$):
$$T^u(t_{\min}) < 2^{H_0}(t_{\min} + 1), \qquad T^v(t_{\min}) < 2^{H_0}(t_{\min} + 1), \qquad T^p(t_{\min}) > 2^H(t_{\min} + 1).$$

Let $a \in [u, p]$ be the **first** step exceeding $2^H(t_{\min} + 1)$ and $b \in [p, v)$ be the **last** step exceeding $2^H(t_{\min} + 1)$.
- Every index in $[u, a)$ lies in the low-altitude slice $A_H = \{r < S : T^r(t_{\min}) \le 2^H(t_{\min} + 1)\}$, and `collatzShort_iter_growth_exact` gives $2^{(a - u) + (H - H_0)} < 3^{a - u}$. By the certified power inequality $3^{193} < 2^{306}$, this forces **$193(H - H_0) < 113(a - u)$**.
- Every index in $(b, v)$ lies in $A_H$ (strictly disjoint from $[u, a)$ since $a \le p \le b$), and `collatzShort_iter_decay_exact` gives $2^{H - H_0} < 2^{v - b}$, forcing **$H - H_0 \le v - 1 - b$**.
- Adding the two disjoint sets yields the **exact single-excursion slice count**:
  $$113 \cdot |A_H \cap [u, v)| \;\ge\; 113(a - u) + 113(H - H_0) \;>\; 306(H - H_0)!$$

Now apply **pigeonhole strictly inside $A_H$**: if $2^H(t_{\min} + 1) \le 2^L$ and `HasBinaryComplexityLe tMin S L B` holds with $B < |A_H|$, then two distinct indices $r_1, r_2 \in A_H$ share the same length-$L$ binary parity prefix, forcing by `binary_collision_bounds`:
$$2^L \;\le\; |T^{r_2}(t_{\min}) - T^{r_1}(t_{\min})| \;<\; 2^H(t_{\min} + 1) \;\le\; 2^L,$$
an immediate contradiction! Hence **$|A_H| \le B$** unconditionally!

---

## 2. Theorem 24.1 — Universal Height-Slice Local-Scale Complexity Law

*Lean 4 verification:*
- [`theorem_24_1_unconditional_height_slice_complexity`](../lean/CollatzResearch/Doc24HeightSliceComplexityAndUncertainty.lean) (**100% unconditional**)
- [`theorem_24_1_microscopic_local_complexity_under_barina68`](../lean/CollatzResearch/Doc24HeightSliceComplexityAndUncertainty.lean) (Barina $2^{68}$ + one-sided `LMN1995_GeneralBound`)

Setting $u = 0$, $v = S$, and $H_0 = 0$ (where $T^0(t_{\min}) = T^S(t_{\min}) = t_{\min} < t_{\min} + 1$) yields:
- **100% Unconditionally:** For EVERY $H \ge 1$ and $L$ with $2^H(t_{\min} + 1) \le 2^L$, if $p_w(L) < S$ then **$306 H < 113 \cdot p_w(L)$**.
- **Under Barina $2^{68}$ + One-Sided LMN (`tMin + 1 ≤ 2 ^ E(K)` where `E(K) = Nat.log2 K + 1 + 27 * (Nat.log2 K + 3)^2`, $E_{36} = 41{,}104$):**
  - At **EVERY** scale $L$ with $341 \cdot E(K) \le L < \frac{10}{27} S$ (starting at just **$L = 14{,}016{,}464$**, only $0.0123\%$ of $S$ at the Barina floor!), **$p_w(L) > \frac{27}{10} L$** (zero additive offset!).
  - At **EVERY** scale $L$ with $4 \cdot E(K) \le L < S/2$ (starting at just **$L = 164{,}416$**, only $0.000144\%$ of $S$ at the Barina floor!), **$p_w(L) > 2 L$**!

This dramatically strengthens Monograph 23's Theorem 23.1: **even a word whose factor complexity explodes exponentially at large lengths is immediately ruled out if its complexity dips below $2.70 L$ at ANY single scale $L \in [341 E(K), 0.37 S)$!**

---

## 3. Theorem 24.2 — Multi-Valley Complexity Amplification Law

*Lean 4 verification:*
- [`theorem_24_2_unconditional_multi_valley_amplification`](../lean/CollatzResearch/Doc24HeightSliceComplexityAndUncertainty.lean) (**100% unconditional**)
- [`theorem_24_2_no_4_5_6_IET_with_two_deep_valleys_under_barina68`](../lean/CollatzResearch/Doc24HeightSliceComplexityAndUncertainty.lean) (Barina $2^{68}$ + one-sided `LMN1995_GeneralBound`)

If a primitive cycle executes $V \ge 1$ separated excursions `u 0 < p 0 < u 1 < ... < p (V - 1) < u V = S` (`HasSeparatedValleys`) dropping below $2^{H_0}(t_{\min} + 1)$ at every valley $u_k$ and rising above $2^H(t_{\min} + 1)$ at every peak $p_k$ ($H_0 < H$), then summing our single-excursion slice count across the $V$ pairwise disjoint intervals $[u_k, u_{k+1})$ proves **100% unconditionally**:
$$306 \cdot V \cdot (H - H_0) \;<\; 113 \cdot p_w(L) \qquad \big(2^H(t_{\min} + 1) \le 2^L\big)!$$

### Breaking Past the Single-Valley $\alpha_* \approx 2.7095$ Barrier

| Deep Valleys $V$ | Guaranteed Local Slope $> \frac{306}{113} V$ | Newly Excluded IET Classes (with $\ge V$ deep valleys) |
|---|---|---|
| $V = 1$ | $> 2.708$ | ALL 2-IETs ($L+1$), ALL 3-IETs ($2L+1$) |
| **$V = 2$** | **$> 5.416$** | **ALL 4-IETs ($3L+1$), ALL 5-IETs ($4L+1$), ALL 6-IETs ($5L+1$)** |
| $V = 3$ | $> 8.124$ | ALL 7-, 8-, 9-IETs |
| $V = 10$ | $> 27.080$ | ALL $(d+1)$-IETs up to $d = 27$ |
| $V = 94$ | $> 254.549$ | ALL $(d+1)$-IETs up to $d = 254$ |

Explicitly, Theorem 24.2(b) proves under Barina $2^{68}$ + one-sided LMN that whenever $H \ge 15(H_0 + E(K)) + 15$, **NO 4-IET, NO 5-IET, and NO 6-IET can have $V \ge 2$ separated deep valleys** (because $612(H - H_0) < 565(H + E) + 113$ implies $47 H < 612 H_0 + 565 E + 113$, impossible!).

---

## 4. Theorem 24.3 — Universal Complexity–Discrepancy Uncertainty Principle

*Lean 4 verification:*
- [`theorem_24_3_unconditional_complexity_discrepancy_uncertainty`](../lean/CollatzResearch/Doc24HeightSliceComplexityAndUncertainty.lean) (**100% unconditional**)
- [`theorem_24_3_polynomial_and_kIET_discrepancy_under_barina68`](../lean/CollatzResearch/Doc24HeightSliceComplexityAndUncertainty.lean) (Barina $2^{68}$ + one-sided `LMN1995_GeneralBound`)

Define the cycle's **one-sided staircase oscillation** `HasStaircaseOscLe tMin S Δ`:
$$\forall\, 0 \le q \le t < K, \qquad \left\lfloor \frac{t S}{K} \right\rfloor - \left\lfloor \frac{q S}{K} \right\rfloor \;\le\; (a_t - a_q) + \Delta$$
(note that any two-sided Christoffel discrepancy $|a_j - \lfloor j S / K \rfloor| \le D$ automatically implies $\Delta \le 2 D$).

1. **100% Unconditional Odd & Even Dynamic-Range Control:** Because $3^K < 2^S$ implies $3^{t - q} < 2^{\Delta + 1} \cdot 2^{a_t - a_q}$ for all $q \le t < K$, every odd element obeys $x_t < 2^{\Delta + 1}(t_{\min} + K)$, and locating the last odd step $r_0 \le r$ shows every compressed iterate (odd OR even!) obeys:
   $$\forall\, r < S, \qquad T^r(t_{\min}) \;<\; 2^{\Delta + 2}(t_{\min} + K).$$
2. **100% Unconditional Uncertainty Inequality:** For EVERY length $L$ and complexity bound $p_w(L) \le B < S$:
   $$2^L \;<\; 2^{\Delta + 2} \cdot (t_{\min} + K).$$
3. **Consequences Across ALL $k$-IETs & Quadratic/Polynomial Complexity (Barina $2^{68}$ + One-Sided LMN):**
   - **Arbitrary $(d+1)$-IET ($p_w(L) \le d L + 1$, ANY $d \ge 1$):** Forces $\Delta > \frac{S - 2}{d} - E(K) - 3$! At the Barina floor ($S \ge 114{,}208{,}327{,}604$):
     - **ANY 4-IET ($d = 3$):** **$\Delta > 38{,}069{,}401{,}427$** — over **$90.3\%$** of the absolute physical ceiling $S - K = 42{,}150{,}895{,}613$!
     - **ANY 100-IET ($d = 99$):** **$\Delta > 1{,}153{,}578{,}363$** (over 1.15 billion bits of staircase oscillation!).
   - **Arbitrary Quadratic-Complexity Cycle ($p_w(L) \le L^2$, e.g., 3D billiard / non-primitive morphic words):**
     Evaluating at $L = \lfloor \sqrt{S - 1} \rfloor$ and using the exact quadratic dominance $(8 E(b))^2 < 2^b$ for all $b \ge 37$ (`sq_8E_lt_two_pow_37`) proves across **ALL $K$ up to $\infty$**:
     - **$\Delta > 296{,}000$** (asymptotically $\Omega(\sqrt{K})$!), AND
     - **Colossal Cycle Maximum (Barina $2^{68}$ ALONE — ZERO LMN needed!):**
       $$\exists\, r < S, \qquad T^r(t_{\min}) \;>\; 2^{337{,}947} \;>\; 10^{101{,}732}$$
       (strictly more than **101,732 decimal digits**!).

---

## 5. Theorem 24.4 — Universal Unbounded-Alphabet Syracuse Local-Scale Complexity Law

*Lean 4 verification:*
- [`theorem_24_4_unconditional_syracuse_local_complexity`](../lean/CollatzResearch/Doc24HeightSliceComplexityAndUncertainty.lean) (**100% unconditional**)
- [`theorem_24_4_syracuse_complexity_27_10_under_barina68`](../lean/CollatzResearch/Doc24HeightSliceComplexityAndUncertainty.lean) (Barina $2^{68}$ + one-sided `LMN1995_GeneralBound`)

Even if the Syracuse exponents $e_j = \nu_2(3 x_j + 1) \in \mathbb{N}^+$ take **arbitrarily many unbounded values** (NOT restricted to $\{1, 2\}$!), define `HasSyracuseComplexityLe tMin S R B` using a codebook of size $\le B$ for all $K$ length-$R$ cyclic factors of $(e_0, \dots, e_{K-1}) \in (\mathbb{N}^+)^K$.

1. **Exact Odd-Orbit Growth Ceiling (`syracuse_odd_iter_growth_exact`):** Since every Syracuse step divides by at least $2$, $2^k(x_k + 1) \le 3^k(t_{\min} + 1)$ for all $k \ge 0$.
2. **Backward Endpoint Pigeonhole + `syracuse_collision_bound`:** Mapping each low-altitude odd endpoint $k < k_{\mathrm{up}}$ ($x_k \le 2^H(t_{\min} + 1)$) bijectively to its backward starting index $i_k = (k + K R - R) \bmod K$ produces two distinct starts sharing a length-$R$ Syracuse factor whenever $B < k_{\mathrm{up}}$, forcing $2 \cdot 3^R < 2^H(t_{\min} + 1)$. Hence whenever $2^H(t_{\min} + 1) \le 2 \cdot 3^R$ and $B < K$, **$193 H < 113 B$**!
3. **Barina $2^{68}$ + One-Sided LMN (`2 ^ ((19 * R) / 12) ≤ 3 ^ R`):** Setting $H = \lfloor \frac{19 R}{12} \rfloor - E(K)$ yields the exact slope $\frac{193 \cdot 19}{113 \cdot 12} = \frac{3667}{1356} \approx 2.70428 > 2.70 = \frac{27}{10}$, proving:
   - At **EVERY** microscopic Syracuse scale $R$ with $400 E(K) + 400 \le R < \frac{10}{27} K$ (starting at just **$R = 16{,}442{,}000$** — $0.0228\%$ of $K$!), NO primitive cycle has $p_{\mathrm{Syr}}(R) \le \frac{27}{10} R$!
   - Globally at $R = \lfloor \frac{10 (K - 100{,}000{,}001)}{27} \rfloor$, NO primitive cycle has $p_{\mathrm{Syr}}(R) \le \frac{27}{10} R + 100{,}000{,}000$!

---

## 6. Honest Frontier Map After Monographs 1–24

Combining Monographs 21–24, any hypothetical non-trivial primitive positive integer Collatz cycle (`IsPrimitiveMinCycle tMin S`, $2 \le t_{\min}$) MUST simultaneously satisfy **all** of the following machine-verified obstructions (under Barina $2^{68}/2^{71}$ + LMN 1995):

| Structural Dimension | Machine-Verified Lower Bound / Exclusion | Monograph |
|---|---|---|
| **Local minima $m$** | $m \ge 94$ (pure Lean 4 kernel under $2^{71}$; $m \ge 97$ parameterized) | [Doc 21](21-iterated-double-step-tower-and-world-record-m93.md) |
| **Cycle length $(K, S)$** | $K \ge 72{,}057{,}431{,}991$, $S \ge 114{,}208{,}327{,}604$, $D > 2^{72.05\text{B}}$ | [Docs 13, 16](13-certified-exponentiation-and-record-cycle-exclusions.md) |
| **Dynamic range $x_{\max}$** | $x_{\max} \ge 2 t_{\min} + 3$ (unconditional); **$x_{\max} > 2 t_{\min} + 8{,}000{,}000$** ($\Omega(K/\log^2 K)$) | [Docs 22, 23](23-symbolic-complexity-and-global-delocalization.md) |
| **Christoffel delocalization** | Span **$W > \frac{4}{7} K$ ($> 41.17\text{B}$)**; **$t_{\min}$-arc $40{,}000 L < K$**; **Global Hamming $d_{\mathrm{Ham}} > 300{,}000$ ($\Omega(\sqrt{K})$)** | [Docs 22, 23](23-symbolic-complexity-and-global-delocalization.md) |
| **Microscopic binary complexity** | **$p_w(L) > 2 L$** for ALL $L \ge 164{,}416$; **$p_w(L) > 2.70 L$** for ALL $L \ge 14{,}016{,}464$ | **Doc 24** |
| **Macroscopic binary & Syracuse complexity** | **$p_w(L) > 2.70 L + 200\text{M}$**; **$p_{\mathrm{Syr}}(R) > 2.70 R + 100\text{M}$** (unbounded alphabet); NO periodic overlap $\ge \frac{3}{8} S$ | [Doc 23](23-symbolic-complexity-and-global-delocalization.md), **Doc 24** |
| **Multi-valley complexity** | **$V \ge 2$ deep valleys $\implies$ slope $> 5.415$** (NO 4-, 5-, or 6-IET with $\ge 2$ deep valleys!) | **Doc 24** |
| **Higher $k$-IETs & quadratic complexity** | 4-IET $\implies \Delta > 38.06\text{B}$; 100-IET $\implies \Delta > 1.15\text{B}$; $p_w(L) \le L^2 \implies \Delta > 296\text{k}$ & $M_{\mathrm{all}} > 10^{101{,}732}$ | **Doc 24** |
| **Exact Stern–Brocot algebra (unconditional)** | Exact parent dets ($u$ & $v$) at ALL $0 \le t < K$; $\gcd(B_t(K, S), 2^S - 3^K) = 1$ for ALL $t$ | [Docs 17, 22, 23](23-symbolic-complexity-and-global-delocalization.md) |

**Exact Remaining Open Barrier:** The full arbitrary unbounded-$m$ Weak Collatz Conjecture remains **OPEN**. What survives is the **high-complexity, globally delocalized, large-dynamic-range regime** — e.g., positive-entropy unstructured binary words ($p_w(L) \sim 2^{\beta L}$ with $\beta > 0$) whose pigeonhole collision length shrinks to $L = O(\log S) \ll \log_2 t_{\min}$, where collision-based methods cannot beat the Baker/LMN horizon $O(\log^2 K)$ and genuinely new global Diophantine or 2-adic/3-adic equidistribution methods are required to rule out $(2^S - 3^K) \mid B_S(w)$.

---

## 7. Verification & Reproducibility

- **Pure Lean 4 Formalization:** [`lean/CollatzResearch/Doc24HeightSliceComplexityAndUncertainty.lean`](../lean/CollatzResearch/Doc24HeightSliceComplexityAndUncertainty.lean) (1,781 lines, zero `sorry`, zero `native_decide`, zero custom axioms, zero Mathlib).
- **Axiom Audit:** All 10 newly audited public theorems verified in [`lean/CollatzResearch/AxiomAudit.lean`](../lean/CollatzResearch/AxiomAudit.lean) (212 total audited theorems).
- **Independent Python Verification & CLI:**
  ```bash
  PYTHONPATH=src python3 -m collatz_research.cli height-slice
  PYTHONPATH=src python3 experiments/frontier_study.py height-slice
  PYTHONPATH=src python3 -m unittest discover -s tests
  ```
