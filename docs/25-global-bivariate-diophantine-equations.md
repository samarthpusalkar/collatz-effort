# Monograph 25: Global Bivariate & $(p, q)$-adic Diophantine Equations Beyond Collatz

> **Scope & Scientific Honesty:** Every theorem in this monograph is **100% unconditional** in pure zero-Mathlib Lean 4 ([`Doc25GlobalBivariateDiophantineEquations.lean`](../lean/CollatzResearch/Doc25GlobalBivariateDiophantineEquations.lean), 1,351 lines, 16 kernel-audited theorems, **zero** Barina bounds, **zero** LMN/Baker assumptions, **zero** `sorry`, **zero** `native_decide`). Rather than merely specializing to the $(2, 3)$ Collatz map, we lift the entire algebraic machinery discovered in Monographs 17–24 to **arbitrary bivariate integers $(X, Y) \in \mathbb{Z}^2$** and **arbitrary coprime bases $(p, q)$**, discovering and **completely solving** genuinely new global Diophantine equation families that strictly transcend $(2, 3)$ Collatz. The full unstructured $(2, 3)$ Collatz Conjecture remains open, and we explicitly delineate what is unconditionally solved here versus what remains open.

---

## Executive Summary

By lifting the Stern–Brocot Christoffel numerators $B_w$ and denominators $D_w$ from $(2, 3)$ to arbitrary bivariate integer polynomials over $(X, Y) \in \mathbb{Z}^2$, we uncover a hidden algebraic factor $(X - 1)$ that governs **every** $(p, q)$-affine cycle equation simultaneously:

| Family | Theorem | Exact Global Statement (100% Unconditional) | Lean 4 Symbol |
| :--- | :--- | :--- | :--- |
| **1. Bivariate Stern–Brocot Determinant** | **Theorem 25.1** | $B_u(X,Y) D_v(X,Y) - B_v(X,Y) D_u(X,Y) = (X - 1) X^{S_v - 1} Y^{K_u - 1}$ for all $(X, Y) \in \mathbb{Z}^2$, plus exact 1-step rotation law and both rotated parent determinants ($u$ and $v$) for all $0 \le t < K$ | `theorem_25_1_bivariate_sb_exact_det`, `theorem_25_1_rotChrBXY_one_step`, `theorem_25_1_bivariate_rotated_sb_det` |
| **2. Universal $(p, q)$-Christoffel GCD & $q \equiv 1 \pmod 4$ Solution** | **Theorem 25.2** | $\gcd(\|B_t(K, S; p, q)\|, \|p^S - q^K\|) \mid (p - 1)$ for all coprime $p, q \ge 2$; universal coprimality for $p = 2$ and all odd $q \ge 3$ ($3n+1, 5n+1, 7n+1, \dots$); **ZERO solutions** to $(2^S - q^K) \mid B_t(K, S; 2, q)$ ($q^K < 2^S$) for ALL $q \equiv 1 \pmod 4$ | `theorem_25_2_universal_pq_christoffel_gcd`, `theorem_25_2_universal_two_q_christoffel_coprime`, `theorem_25_2_no_positive_christoffel_cycle_q_mod4_eq_1` |
| **3. Even-Exponent Catalan–Pillai & Negative Christoffel Uniqueness** | **Theorem 25.3** | $2^S + 1 = q^{2m} \iff (q, m, S) = (3, 1, 3)$ (unique); $2^S - 1 = q^{2m}$ has **ZERO solutions**; $(q^{2m} - 2^S) \mid B_t(2m, S; 2, q)$ ($2^S < q^{2m}$, $q \ge 3$ odd) has the **UNIQUE solution** $(q, m, S) = (3, 1, 3)$ | `theorem_25_3_catalan_even_plus_one`, `theorem_25_3_catalan_even_minus_one`, `theorem_25_3_negative_even_christoffel_unique` |
| **4. Universal $(p, q)$-adic $W$-Window Non-Vanishing** | **Theorem 25.4** | For every coprime $p, q \ge 2$ and every contiguous window perturbation $a'$ of $\mathrm{chr}(K, S)$ on $[r_{\min}, r_{\max}]$ with $a'[r_{\min}] \ne c[r_{\min}]$, the factored quotient $\Omega_{p,q}$ satisfies $p \nmid \Omega_{p,q}$ (hence $\Omega_{p,q} \ne 0$) | `theorem_25_4_universal_pq_window_nonvanishing` |
| **5. Universal $(p, q)$-Affine Collision & Critical Slope $\alpha_*(p, q)$** | **Theorem 25.5** | For every coprime $2 \le p < q$ and every $(p, q)$-affine map $T$: $p^L (T^L b - T^L a) = q^R (b - a)$, forcing $p^L \le b - a$ and $q^R \le T^L b - T^L a$; $p^L (T^L x + q - 1) \le q^L (x + q - 1)$ and $x \le p^d T^d x$; excursion law $p^{r_{\mathrm{up}} + H} < q^{r_{\mathrm{up}}}$ with critical slope $\alpha_*(p, q) = \frac{\ln q}{\ln(q/p)} \sim p \ln p \to \infty$ | `theorem_25_5_universal_pq_collision`, `theorem_25_5_universal_pq_growth_and_decay`, `theorem_25_5_pq_height_slice_excursion` |

---

## 1. Bivariate Cycle Polynomials and the Exact Stern–Brocot Determinant (Theorem 25.1)

For any binary parity word $w \in \{0, 1\}^*$ with length $S_w = |w|$ and odd-step count $K_w = |w|_1$, define the **bivariate cycle numerator** $B_w(X, Y) \in \mathbb{Z}[X, Y]$ and **bivariate denominator** $D_w(X, Y) \in \mathbb{Z}[X, Y]$ by:

$$
B_w(X, Y) = \sum_{i=0}^{K_w - 1} Y^{K_w - 1 - i} X^{a_i}, \qquad D_w(X, Y) = X^{S_w} - Y^{K_w},
$$

where $0 \le a_0 < a_1 < \dots < a_{K_w - 1} < S_w$ are the indices of `1` in $w$. At $(X, Y) = (2, 3)$, this recovers the exact Collatz cycle numerator and denominator; at $(X, Y) = (p, q)$, it gives the exact cycle numerator and denominator of the generalized $(p, q)$-Collatz system ($q x + 1$ divided by $p$).

### Theorem 25.1(a): Exact Bivariate Stern–Brocot Determinant

For **every** $(X, Y) \in \mathbb{Z}^2$ and **every** Stern–Brocot pair $(u, v)$ (generated inductively from root $([1], [1, 0])$ via $(u, v) \mapsto (u, u \Vert v)$ and $(u, v) \mapsto (u \Vert v, v)$):

$$
B_u(X, Y) D_v(X, Y) - B_v(X, Y) D_u(X, Y) = (X - 1)\, X^{S_v - 1}\, Y^{K_u - 1}.
$$

**Why the factor $(X - 1)$ is a structural revelation:**
In $(2, 3)$ Collatz, $X - 1 = 2 - 1 = 1$, so the factor was completely invisible! Lifting to $\mathbb{Z}[X, Y]$ exposes $(X - 1)$ immediately at the root pair $u = [1]$ ($B_u = 1$, $D_u = X - Y$) and $v = [1, 0]$ ($B_v = 1$, $D_v = X^2 - Y$):

$$
1 \cdot (X^2 - Y) - 1 \cdot (X - Y) = X^2 - X = (X - 1) X^1 Y^0.
$$

Under the concatenation laws $B_{u \Vert v}(X, Y) = Y^{K_v} B_u(X, Y) + X^{S_u} B_v(X, Y)$ and $D_{u \Vert v}(X, Y) = Y^{K_v} D_u(X, Y) + X^{S_u} D_v(X, Y)$, left descent multiplies the determinant by $X^{S_u}$ and right descent multiplies it by $Y^{K_v}$, preserving the factor $(X - 1)$ verbatim across the entire infinite Stern–Brocot tree.

### Theorem 25.1(b)–(c): Bivariate 1-Step Rotation Law & Rotated Determinants

For any $K \ge 1$, $S \in \mathbb{N}$, and cyclic rotation index $t \in \mathbb{N}$, define the rotated bivariate Christoffel numerator:

$$
B_t(K, S; X, Y) = \sum_{i=0}^{K-1} Y^{K - 1 - i} X^{\lfloor (t + i) S / K \rfloor - \lfloor t S / K \rfloor}, \qquad e_t = \left\lfloor \frac{(t+1)S}{K} \right\rfloor - \left\lfloor \frac{t S}{K} \right\rfloor.
$$

Then for **every** $(X, Y) \in \mathbb{Z}^2$:

$$
Y \cdot B_t(K, S; X, Y) + (X^S - Y^K) = X^{e_t} \cdot B_{t+1}(K, S; X, Y).
$$

Furthermore, for **every** $(X, Y) \in \mathbb{Z}^2$ with $X \ne 0$, $Y \ne 0$, and **every** Stern–Brocot pair $(u, v)$ with mediant $w = u \Vert v$ ($K = K_u + K_v$, $S = S_u + S_v$):

1. **Parent $u$ (all $0 \le t < K$):**
   $$B_t(K, S; X, Y) D_u(X, Y) - B_{t \bmod K_u}(K_u, S_u; X, Y) D_w(X, Y) = -(X - 1)\, X^{S - 1 - \lfloor t S / K \rfloor}\, Y^{K_u - 1 + t}.$$
2. **Parent $v$ (all $1 \le t < K$ when $K_v \ge 1$):**
   $$B_t(K, S; X, Y) D_v(X, Y) - B_{(t + K_u K_v - K_u) \bmod K_v}(K_v, S_v; X, Y) D_w(X, Y) = (X - 1)\, X^{S + S_v - 1 - \lfloor t S / K \rfloor}\, Y^{t - 1}.$$

---

## 2. Universal $(p, q)$-Christoffel GCD Law & Complete $q \equiv 1 \pmod 4$ Solution (Theorem 25.2)

Substituting $(X, Y) = (p, q)$ for arbitrary coprime integers $p, q \ge 2$ into Theorem 25.1(c) yields an immediate, universal divisibility law for **all** $(p, q)$-Christoffel Diophantine equations.

### Theorem 25.2(a)–(b): Universal $(p, q)$-Christoffel GCD & Universal $(2, q)$ Coprimality

For **every** coprime pair $p, q \ge 2$, **every** coprime $(K, S)$ with $2 \le K < S$, and **every** cyclic rotation $t \in \mathbb{N}$:

$$
\gcd\bigl(|B_t(K, S; p, q)|,\; |p^S - q^K|\bigr) \;\Big|\; (p - 1).
$$

*Proof idea:* Let $g = \gcd(|B_t(K, S; p, q)|, |p^S - q^K|)$. By Theorem 25.1(c) applied to the Stern–Brocot decomposition of $(K, S)$, $g$ divides $(p - 1) p^a q^b$. Since $g \mid |p^S - q^K|$ and $\gcd(p, q) = 1$, we have $\gcd(g, p) = \gcd(g, q) = 1$, hence $\gcd(g, p^a q^b) = 1$. Therefore $g \mid (p - 1)$. $\blacksquare$

**Immediate specialization to $p = 2$ (Theorem 25.2(b)):** Since $p - 1 = 1$, for **every** odd $q \ge 3$ ($3n+1, 5n+1, 7n+1, 9n+1, 11n+1, \dots$), **every** coprime $2 \le K < S$, and **every** rotation $t$:

$$
\gcd\bigl(|B_t(K, S; 2, q)|,\; |2^S - q^K|\bigr) = 1.
$$

### Theorem 25.2(c): Complete Global Solution for ALL $q \equiv 1 \pmod 4$ (Zero Solutions!)

Consider the infinite family of positive $(2, q)$-Christoffel Diophantine equations:

$$
(2^S - q^K) \;\Big|\; B_t(K, S; 2, q), \qquad q \equiv 1 \pmod 4,\quad 2 \le K < S,\quad \gcd(K, S) = 1,\quad q^K < 2^S.
$$

**Theorem 25.2(c) proves unconditionally that this entire infinite family has ZERO solutions** across every $q \in \{5, 9, 13, 17, 21, \dots\}$, every coprime $(K, S)$, and every rotation $t$!

*Proof:* By Theorem 25.2(b), $(2^S - q^K) \mid B_t(K, S; 2, q)$ forces $2^S - q^K = 1$. Since $S > K \ge 2$, we have $S \ge 3$, so $2^S \equiv 0 \pmod 4$. Meanwhile $q \equiv 1 \pmod 4$ implies $q^K \equiv 1 \pmod 4$, so $2^S - q^K \equiv 3 \not\equiv 1 \pmod 4$, contradiction. $\blacksquare$

> **Significance:** This completely resolves the positive Christoffel cycle equation for half of all odd generalized Collatz maps ($5n+1, 9n+1, 13n+1, 17n+1, \dots$) in one stroke—with **zero** Baker/LMN bounds and **zero** computational thresholds!

---

## 3. Complete Global Solutions of Even-Exponent Catalan–Pillai Equations (Theorem 25.3)

Universal $(2, q)$ coprimality reduces $(q^K - 2^S) \mid B_t(K, S; 2, q)$ directly to the Catalan–Pillai equation $|2^S - q^K| = 1$. For **all even exponents** $K = 2m$ ($m \ge 1$), we obtain a complete, elementary, 100% unconditional classification across all $q \ge 2$:

1. **Theorem 25.3(a) (`theorem_25_3_catalan_even_plus_one`):** For all $q \ge 2$, $m \ge 1$, $S \in \mathbb{N}$:
   $$2^S + 1 = q^{2m} \iff (q, m, S) = (3, 1, 3).$$
   *Proof:* Write $x = q^m \ge 2$; then $(x - 1)(x + 1) = 2^S$, so $x - 1 = 2^a$ and $x + 1 = 2^b$ with $2^b - 2^a = 2$, uniquely forcing $a = 1, b = 2, x = 3, q = 3, m = 1, S = 3$. $\blacksquare$

2. **Theorem 25.3(b) (`theorem_25_3_catalan_even_minus_one`):** For all $q \ge 2$, $m \ge 1$, $S \in \mathbb{N}$:
   $$2^S - 1 = q^{2m} \quad\text{has ZERO solutions.}$$
   *Proof:* $q^{2m} = (q^m)^2 \equiv 0, 1 \pmod 4$, while $2^S - 1 \equiv 3 \pmod 4$ for $S \ge 2$; $S = 0, 1$ give $q^{2m} \in \{0, 1\}$, impossible for $q \ge 2, m \ge 1$. $\blacksquare$

3. **Theorem 25.3(c) (`theorem_25_3_negative_even_christoffel_unique`):** For **every** odd $q \ge 3$, **every** even $K = 2m$ ($m \ge 1$), **every** $S > 2m$ with $\gcd(2m, S) = 1$ and $2^S < q^{2m}$, and **every** rotation $t$:
   $$(q^{2m} - 2^S) \;\Big|\; B_t(2m, S; 2, q) \implies (q, m, S) = (3, 1, 3).$$
   And $(q, K, S) = (3, 2, 3)$ **is** an actual solution—it corresponds to the famous negative Collatz cycle $\{-5, -7\}$ ($D = 2^3 - 3^2 = -1$, $B_0 = 5$, $B_1 = 7$)! Thus $\{-5, -7\}$ is the **unique** negative even-step Christoffel cycle across the entire infinite family of $(2, q)$-Collatz maps!

---

## 4. Universal $(p, q)$-adic $W$-Window Perturbation Non-Vanishing (Theorem 25.4)

Let $p, q \ge 2$ be **any** coprime integers, $K < S$, and let $c = \mathrm{chr}(K, S) = (\lfloor j S / K \rfloor)_{j=0}^{K-1}$ be the Christoffel position vector. Suppose $a' = (a'_0, \dots, a'_{K-1})$ is any strictly increasing sequence agreeing with $c$ outside a contiguous window $[r_{\min}, r_{\max}]$ ($0 \le r_{\min} \le r_{\max} < K$) with $a'_{r_{\min}} \ne c_{r_{\min}}$. Let $e = \min(c_{r_{\min}}, a'_{r_{\min}})$.

**Theorem 25.4 (`theorem_25_4_universal_pq_window_nonvanishing`):** There exists an integer $\Omega_{p, q} \in \mathbb{Z}$ such that:

$$
B_{a'}(p, q) - B_c(p, q) = p^e \, q^{K - 1 - r_{\max}} \, \Omega_{p, q}, \qquad p \nmid \Omega_{p, q} \quad (\text{hence } \Omega_{p, q} \ne 0).
$$

**Algebraic mechanism:** Every term $j > r_{\min}$ inside $[r_{\min}, r_{\max}]$ has both $a'_j > e$ and $c_j > e$ by strict monotonicity, so its contribution is divisible by $p$. At $j = r_{\min}$, exactly one of $a'_{r_{\min}} - e$ and $c_{r_{\min}} - e$ is $0$ while the other is $\ge 1$, so the $j = r_{\min}$ term is congruent to $\pm q^{r_{\max} - r_{\min}} \not\equiv 0 \pmod p$ because $\gcd(p, q) = 1$. Thus the $(p, q)$-adic window perturbation **never cancels modulo $p$**, generalizing the 2-adic non-vanishing lemma of Monograph 22 to all coprime pairs $(p, q)$.

---

## 5. Universal $(p, q)$-Affine Collision Identity & Critical Complexity Slopes $\alpha_*(p, q)$ (Theorem 25.5)

Let $2 \le p < q$ be **any** coprime integers, and let $T : \mathbb{N} \to \mathbb{N}$ be any generalized $(p, q)$-affine map with step-type predicate $\mathrm{isGrowth} : \mathbb{N} \to \{\mathrm{false}, \mathrm{true}\}$ and shift function $\mathrm{shift} : \mathbb{N} \to \mathbb{N}$ satisfying:
- on divisible steps ($\mathrm{isGrowth}(n) = \mathrm{false}$): $p \cdot T(n) = n$,
- on growth steps ($\mathrm{isGrowth}(n) = \mathrm{true}$): $p \cdot T(n) = q \cdot n + \mathrm{shift}(n)$ with $\mathrm{shift}(n) < q$.

### Theorem 25.5(a): Universal $(p, q)$-Affine Collision Identity

If $a < b$ share the same length-$L$ step-type itinerary and shift values along growth steps, with $R = \mathrm{pqGrowthCount}(L, a)$ growth steps:

$$
T^L(a) < T^L(b), \qquad p^L \bigl(T^L(b) - T^L(a)\bigr) = q^R (b - a),
$$

and since $\gcd(p^L, q^R) = 1$:

$$
p^L \le b - a \qquad \text{and} \qquad q^R \le T^L(b) - T^L(a).
$$

### Theorem 25.5(b)–(c): Universal Growth/Decay Bounds & Critical Slope $\alpha_*(p, q)$

For **every** $(p, q)$-affine map $T$, every $L, d, x \in \mathbb{N}$:

$$
p^L \bigl(T^L(x) + (q - 1)\bigr) \le q^L \bigl(x + (q - 1)\bigr), \qquad x \le p^d \, T^d(x).
$$

Consequently, if an orbit climbs from $x$ in $r_{\mathrm{up}}$ steps past the height ceiling $T^{r_{\mathrm{up}}}(x) + (q - 1) > p^H (x + (q - 1))$, then:

$$
p^{r_{\mathrm{up}} + H} < q^{r_{\mathrm{up}}}.
$$

Taking logarithms gives the exact universal **critical complexity slope** for the combined ascent + descent excursion $r_{\mathrm{up}} + H$:

$$
\frac{r_{\mathrm{up}} + H}{H} > \alpha_*(p, q) := \frac{\ln q}{\ln(q / p)}.
$$

| Coprime Pair $(p, q)$ | Expansion Ratio $q / p$ | Critical Complexity Slope $\alpha_*(p, q) = \frac{\ln q}{\ln(q/p)}$ | Dynamical Regime |
| :--- | :--- | :--- | :--- |
| $(2, 5)$ | $2.500$ | $1.756471$ | Fast expansion ($5n + 1$) |
| $(2, 3)$ | $1.500$ | $2.709511$ | Classical Collatz ($3n + 1$, Monographs 23–24) |
| $(3, 5)$ | $1.667$ | $3.150660$ | Ternary–quinary affine map |
| $(3, 4)$ | $1.333$ | $4.818842$ | Slow ternary expansion |
| $(4, 5)$ | $1.250$ | $7.212567$ | Near-critical expansion |
| $(5, 6)$ | $1.200$ | $9.827469$ | High-slope rigidity |
| $(10, 11)$ | $1.100$ | $25.158858$ | Asymptotic $\alpha_*(p, p+1) \sim p \ln p \to \infty$ |

As $q = p + 1$ with $p \to \infty$, $\alpha_*(p, p+1) = \frac{\ln(p+1)}{\ln(1 + 1/p)} \sim p \ln p \to \infty$: the minimum forced symbolic complexity slope of non-trivial excursions grows **unboundedly**!

---

## 6. Verification & Reproducibility

- **Lean 4 Kernel Proof:** [`lean/CollatzResearch/Doc25GlobalBivariateDiophantineEquations.lean`](../lean/CollatzResearch/Doc25GlobalBivariateDiophantineEquations.lean) (1,351 lines, 16 audited theorems, zero `sorry`, zero `native_decide`, zero custom axioms).
- **Axiom Audit:** Registered in [`lean/CollatzResearch/AxiomAudit.lean`](../lean/CollatzResearch/AxiomAudit.lean); verified via `lake build && lake env lean CollatzResearch/AxiomAudit.lean` (228 audited theorems across 40,354 lines of pure zero-Mathlib Lean 4).
- **Python Verification & CLI:**
  ```bash
  PYTHONPATH=src python3 -m collatz_research.cli global-diophantine
  PYTHONPATH=src python3 experiments/frontier_study.py global-diophantine
  PYTHONPATH=src python3 -m unittest discover -s tests -v
  ```
- **What Remains Open:** While Theorems 25.1–25.5 unconditionally solve the $q \equiv 1 \pmod 4$ positive Christoffel family, the even-exponent Catalan–Pillai and negative even-step Christoffel families, and establish universal $(p, q)$ GCD, window non-vanishing, and collision/excursion laws, the **full unstructured $(2, 3)$ Collatz Conjecture** (excluding arbitrary non-Christoffel high-complexity cycles and proving global orbit convergence for all $n \ge 1$) remains open.
