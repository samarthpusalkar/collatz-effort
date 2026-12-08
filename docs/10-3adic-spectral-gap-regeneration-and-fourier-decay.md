# 10. $3$-Adic Regeneration, Doeblin Spectral Gap & Exact Eisenstein 3-Fiber Fourier Contraction

This monograph executes the second frontier direction from [Monograph 8](08-2adic-log-stabilization-omega-and-barriers.md): formally proving explicit $3$-adic mixing, memory-erasure, spectral-gap, and Fourier-decay theorems for our Lattice Phase Map $P(t)$ and Terence Tao's (2019/2022) Syracuse random variable $\Gamma$ on $(\mathbb{Z}/3^r\mathbb{Z})^\times$ in pure Lean 4.

Every theorem below is machine-verified with zero `sorry` and zero custom axioms in [`lean/CollatzResearch/Doc10ThreeAdicSpectralGap.lean`](../lean/CollatzResearch/Doc10ThreeAdicSpectralGap.lean) and computationally verified in exact rational arithmetic in [`src/collatz_research/phase_dynamics.py`](../src/collatz_research/phase_dynamics.py).

---

## 1. Deterministic $r$-Step $3$-Adic Regeneration for Actual Collatz Orbits

Our $(2,3)$-adic valuation conservation law (Theorem 6.1(3)) states that $\nu_3(2^\ell P(t) + 1) = \nu_2(t + 1) + \nu_3(t + 1)$ for every odd $t \ge 1$. When a trajectory enters any residue class with sufficiently many trailing `1` bits ($\mathrm{rk}(t) \ge r$), something remarkable occurs: **all prior $3$-adic information modulo $3^r$ is completely erased**.

### Theorem 10.1 (Deterministic $r$-Step $3$-Adic Regeneration & Memory Erasure)

*Lean 4 verification:* [`theorem_10_1_deterministic_3adic_regeneration`](../lean/CollatzResearch/Doc10ThreeAdicSpectralGap.lean), [`theorem_10_1_regeneration_memory_erasure`](../lean/CollatzResearch/Doc10ThreeAdicSpectralGap.lean)

For every odd positive integer $t$ and every $r \ge 1$:

1. **Exact $3$-adic congruence:** If $\mathrm{rk}(t) \ge r$ (equivalently $2^r \mid (t + 1)$), then
   $$3^r \;\Big|\; \big(2^{\ell(t)} P(t) + 1\big) \qquad \Longleftrightarrow \qquad P(t) \equiv -2^{-\ell(t)} \pmod{3^r}.$$
2. **Complete memory erasure:** If ANY two odd positive integers $t_1, t_2$ both satisfy $\mathrm{rk}(t_1) \ge r$, $\mathrm{rk}(t_2) \ge r$, and equal halving depth $\ell(t_1) = \ell(t_2)$, then
   $$P(t_1) \equiv P(t_2) \pmod{3^r},$$
   regardless of $t_1 \bmod 3^r$ and $t_2 \bmod 3^r$!

**Proof.**
1. By Theorem 6.1(3), $\nu_3(2^{\ell(t)} P(t) + 1) = \mathrm{rk}(t) + \nu_3(t + 1) \ge r$, so $3^r \mid (2^{\ell(t)} P(t) + 1)$.
2. Subtracting the two congruences yields $3^r \mid 2^\ell (P(t_2) - P(t_1))$. Since $\gcd(3^r, 2^\ell) = 1$, $3^r \mid (P(t_2) - P(t_1))$, hence $P(t_1) \equiv P(t_2) \pmod{3^r}$. $\square$

---

## 2. Exact $r$-Step Collapse of $S_1$ & Pure-$\mathbb{Z}$ Doeblin Spectral Gap

On the finite Markov chain $T_{\mathrm{LatP}}$ over $(\mathbb{Z}/3^r\mathbb{Z})^\times$, the event $x = \mathrm{rk}(t) \ge r$ occurs at EVERY step with probability $\sum_{k=r}^\infty 2^{-k} = 2^{-(r-1)}$ independently of the starting state $t \bmod 3^r$. By Theorem 10.1, whenever $x \ge r$, the chain regenerates from the exact geometric-halving law $\nu_{\mathrm{geom}}(b) = \sum_{\ell=1}^\infty 2^{-\ell} \mathbf{1}_{b \equiv -2^{-\ell} \pmod{3^r}}$, producing an unconditional **Doeblin minorization** of mass $\varepsilon = 2^{-(r-1)}$!

### Theorem 10.2 ($r$-Step Nilpotency of $S_1$ & Pure-$\mathbb{Z}$ Doeblin Total-Variation Spectral Gap)

*Lean 4 verification:* [`theorem_10_2_S1_nilpotent_collapse`](../lean/CollatzResearch/Doc10ThreeAdicSpectralGap.lean), [`theorem_10_2_doeblin_tv_contraction`](../lean/CollatzResearch/Doc10ThreeAdicSpectralGap.lean)

1. **$r$-step collapse of $S_1$:** For any starting integer $t$, any $r \ge 1$, and any $x \ge r$, iterating $2 a_{s+1} = 3 a_s + 1$ ($S_1$) $x$ times forces $3^r \mid (a_x + 1)$ (i.e., $a_x \equiv -1 \pmod{3^r}$ identically for ALL $t$).
2. **Pure-$\mathbb{Z}$ Doeblin Minorization & Total-Variation Spectral Gap:** Let $T$ be ANY integer-scaled Markov matrix on $\{0, \dots, n - 1\}$ with column sums $D$ admitting a Doeblin minorization $T_{i, j} = \nu_i + R_{i, j}$ where the residual matrix $R$ satisfies $\sum_{i=0}^{n-1} |R_{i, j}| \le D - \varepsilon$ for all $j$. Then for EVERY pair of equal-mass vectors $\mu_1, \mu_2$ ($\sum_i \mu_1(i) = \sum_i \mu_2(i)$) and EVERY $k \ge 0$:
   $$\big\|T^k \mu_1 - T^k \mu_2\big\|_1 \;\le\; (D - \varepsilon)^k \big\|\mu_1 - \mu_2\big\|_1 \qquad \text{(normalized: } \le (1 - \varepsilon/D)^k \|\mu_1 - \mu_2\|_1\text{)}.$$

**Proof.** Part (1) follows immediately from `theorem_6_6_S1_iter_matches_lattice_collapse` ($2^x(a_x + 1) = 3^x(t + 1)$) and $\gcd(2^x, 3^r) = 1$. For Part (2), because $\sum_j (\mu_1(j) - \mu_2(j)) = 0$, the rank-$1$ minorization component $\nu_i \sum_j (\mu_1(j) - \mu_2(j))$ vanishes identically: $(T\mu_1 - T\mu_2)_i = (R(\mu_1 - \mu_2))_i$. Applying the $\ell^1$ triangle inequality and swapping summation order (`matVec_l1_contraction`) yields $\|R v\|_1 \le (D - \varepsilon) \|v\|_1$. Since $T$ preserves equal mass, induction on $k$ completes the proof. $\square$

### Exact Rational Spectral Gap Table (`PYTHONPATH=src python3 -m collatz_research.cli doeblin 2`)

| Order $r$ | Modulus $3^r$ | Theoretical Doeblin $\varepsilon = 2^{-(r-1)}$ | Exact Doeblin $\varepsilon_{\mathrm{exact}}$ | Exact Dobrushin $\delta(T_{\mathrm{LatP}})$ | Guaranteed Bound $1 - 2^{-(r-1)}$ |
|---:|---:|---:|---:|---:|---:|
| $1$ | $3$ | $1$ | $1.000000$ | **$0$** (exact 1-step mixing!) | $0$ |
| $2$ | $9$ | $1/2$ | $9/14 \approx 0.642857$ | **$5/14 \approx 0.357143$** | $1/2 = 0.500000$ |
| $3$ | $27$ | $1/4$ | $0.254326$ | **$0.742696$** | $3/4 = 0.750000$ |

---

## 3. $3$-Adic LTE for $2 \bmod 3^r$ & Exact Eisenstein 3-Fiber Fourier Contraction

Recall from Theorem 6.6 that Tao's Syracuse stationary random variable $\Gamma \in \mathbb{Z}_3^\times$ satisfies the renewal identity $\mu = \frac{1}{2} S_1 \mu + \frac{1}{2} M_2 \mu$, and $\Psi \stackrel{d}{=} 2^{-1}\Gamma$. Taking the $3$-adic Fourier transform $\widehat{\Gamma}(\xi) = \mathbb{E}[e(\xi \Gamma / 3^r)]$ gives the exact two-term recurrence:

$$2 \widehat{\Gamma}(2\xi) - \widehat{\Gamma}(\xi) = e\!\left(\frac{\xi}{3^r}\right) \widehat{\Gamma}(3\xi).$$

Iterating $\xi \mapsto 2^j \xi$ around the full multiplicative orbit of $2$ modulo $3^r$ (length $d = \varphi(3^r) = 2 \cdot 3^{r-1}$) produces the exact closed-form recursion linking order $3^r$ strictly to order $3^{r-1}$:

$$\big(2^d - 1\big) \widehat{\Gamma}(\xi) = \sum_{j=0}^{d - 1} 2^{d - 1 - j} e\!\left(\frac{2^j \xi}{3^r}\right) \widehat{\Gamma}\!\big(3 \cdot 2^j \xi\big).$$

Now observe that for $r \ge 2$, the lower-order frequency $3 \cdot 2^j \xi \bmod 3^r$ is periodic in $j$ with period **$d' = d/3 = 2 \cdot 3^{r-2}$**! Grouping each triple $\{j,\; j + d',\; j + 2d'\}$ factors out a pure **Eisenstein integer** $X^2 + X\omega^{\pm 1} + \omega^{\pm 2} \in \mathbb{Z}[\omega]$ (where $X = 2^{d'}$ and $\omega = e^{2\pi i / 3}$):

$$\big(2^d - 1\big) \widehat{\Gamma}(\xi) = \sum_{j=0}^{d' - 1} 2^{d - 1 - j - 2d'} e\!\left(\frac{2^j \xi}{3^r}\right) \Big(X^2 + X \omega^{\pm 1} + \omega^{\pm 2}\Big) \widehat{\Gamma}\!\big(3 \cdot 2^j \xi\big).$$

### Theorem 10.3 (3-Adic LTE, Eisenstein 3-Fiber Contraction & Exact Rational Measures)

*Lean 4 verification:* [`theorem_10_3_two_pow_half_period_lte`](../lean/CollatzResearch/Doc10ThreeAdicSpectralGap.lean), [`theorem_10_3_two_pow_full_period_lte`](../lean/CollatzResearch/Doc10ThreeAdicSpectralGap.lean), [`theorem_10_3_eisenstein_3fiber_contraction`](../lean/CollatzResearch/Doc10ThreeAdicSpectralGap.lean), [`theorem_10_3_base_r1_r2_fourier_bounds`](../lean/CollatzResearch/Doc10ThreeAdicSpectralGap.lean), [`theorem_10_3_exact_stationary_mod9`](../lean/CollatzResearch/Doc10ThreeAdicSpectralGap.lean)

1. **Exact $3$-adic LTE for $2$ (primitive root structure):** For EVERY $r \ge 1$:
   $$3^r \mid \big(2^{3^{r-1}} + 1\big), \quad 3^{r+1} \nmid \big(2^{3^{r-1}} + 1\big), \qquad 3^r \mid \big(2^{2 \cdot 3^{r-1}} - 1\big), \quad 3^{r+1} \nmid \big(2^{2 \cdot 3^{r-1}} - 1\big).$$
   In particular, $2^{d'} \equiv 1 + c \cdot 3^{r-1} \pmod{3^r}$ with $3 \nmid c$, proving that $e(2^{j+d'}\xi / 3^r) / e(2^j \xi / 3^r) = \omega^{\pm 1}$ is an exact primitive cube root of unity for every primitive frequency $3 \nmid \xi$.
2. **Exact Eisenstein 3-Fiber Contraction Identity:** Writing $X^2 + X\omega + \omega^2 = (X^2 - 1) + (X - 1)\omega \in \mathbb{Z}[\omega]$ with algebraic norm $\mathrm{N}(a + b\omega) = a^2 - ab + b^2$, we have for EVERY integer $X \ge 2$:
   $$\mathrm{N}\!\big(X^2 + X\omega + \omega^2\big) = (X - 1)^2 (X^2 + X + 1) \;<\; (X^2 + X + 1)^2.$$
   Hence every ascent $3^{r-1} \to 3^r$ multiplies the primitive Fourier upper bound by the strict contraction factor $\frac{X - 1}{\sqrt{X^2 + X + 1}} < 1$!
3. **Sharp Base Bounds & Kernel-Verified Mod-9 Exact Measures:**
   - At $r = 1$: $\mathrm{N}(2 + \omega) / 3^2 = 3/9 = 1/3 \implies |\widehat{\Psi}(1)| = |\widehat{\Gamma}(1)| = 1/\sqrt{3} \approx 0.577350$.
   - At $r = 2$ ($X = 4$): $\frac{4 - 1}{\sqrt{21}} = \sqrt{3/7}$, yielding the combined analytic bound $|\widehat{\Psi}(\xi)| = |\widehat{\Gamma}(2^{-1}\xi)| \le \sqrt{1/3 \cdot 3/7} = 1/\sqrt{7} \approx 0.377964$ (matching the exact numerical maximum $0.377924$ to **$0.01\%$**!).
   - Directly verified in the Lean 4 kernel with **zero axioms** (`theorem_10_3_exact_stationary_mod9`): on $(\mathbb{Z}/9\mathbb{Z})^\times = \{1, 2, 4, 5, 7, 8\}$, $\pi_{\mathrm{Syr}} = \frac{1}{63}(8, 16, 11, 4, 2, 22)$ and $\pi_{\mathrm{LatP}} = \frac{1}{63}(16, 11, 22, 8, 4, 2)$ satisfy BOTH $2\pi_{\mathrm{Syr}} = S_1 \pi_{\mathrm{Syr}} + M_2 \pi_{\mathrm{Syr}}$ AND $\pi_{\mathrm{LatP}}(a) = \pi_{\mathrm{Syr}}(2a \bmod 9)$ identically.

**Proof.** Part (1) proceeds by induction on $r$ using $A^3 + 1 = (A + 1)(3 + S(S - 3))$ with $S = A + 1 = 3^r q$ ($3 \nmid q$) and $A^2 - 1 = (A + 1)(A - 1)$ with $\gcd(3^{r+1}, A - 1) = 1$. Part (2) factors $X^2 - 1 = (X - 1)(X + 1)$ to pull out $(X - 1)^2$ from $\mathrm{N}(X^2 - 1, X - 1)$, leaving $(X + 1)^2 - (X + 1) + 1 = X^2 + X + 1 > (X - 1)^2$. Part (3) is directly verified by `decide`. $\square$
