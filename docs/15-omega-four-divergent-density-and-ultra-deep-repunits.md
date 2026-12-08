# 15. Complete Classification of $\omega(3^s) \le 3$, $> 63.09\%$ Divergent-Orbit Density, Dual-Shadow Dichotomy & Ultra-Deep Repunit Collapse ($> 5.7 \times 10^{24}\times$)

This monograph delivers three sharp, completely unconditional breakthroughs attacking Barrier 2 (binary Hamming weights $\omega(3^s)$, divergent-orbit density/shadow constraints, and universal repunit post-peak collapse) from [Monographs 4](04-decomposition-and-popcount.md), [8](08-2adic-log-stabilization-omega-and-barriers.md), and [11](11-shadow-phase-duality-divergent-density-and-repunit-descent.md).

Every theorem below is machine-verified with zero `sorry`, zero `native_decide`, and zero custom axioms in [`lean/CollatzResearch/Doc15OmegaFourDivergentAndDeepRepunits.lean`](../lean/CollatzResearch/Doc15OmegaFourDivergentAndDeepRepunits.lean) and computationally checked in [`src/collatz_research/phase_dynamics.py`](../src/collatz_research/phase_dynamics.py).

---

## 1. Complete Elementary Classification of $\omega(3^s) \le 3$ & Unconditional $\omega(3^s) \ge 4$ for ALL $s \ge 5$

In [Monograph 8](08-2adic-log-stabilization-omega-and-barriers.md) (Theorem 8.2), we formalized Gersonides's (1343) Theorem to prove $\omega(3^s) \ge 3$ for all $s \ge 3$ and $\omega(3^s) \ge 4$ for all odd $s \ge 3$. Remarkably, combining our Lifting The Exponent Lemma (`v2_three_pow_even_sub_one`) with a mod-$3$ parity lock and a single difference-of-squares factorization yields an elementary **6-line pure-$\mathbb{N}$ proof** eliminating even exponents $s = 2m \ge 6$ as well — giving the **complete classification of $\omega(3^s) \le 3$ over all $s \in \mathbb{N}$** with zero Baker or Schmidt Subspace machinery!

### Theorem 15.1 (Complete Classification of $\omega(3^s) \le 3$ & $\omega(3^s) \ge 4$ for ALL $s \ge 5$)

*Lean 4 verification:* [`theorem_15_1_omega_3s_ge4`](../lean/CollatzResearch/Doc15OmegaFourDivergentAndDeepRepunits.lean), [`theorem_15_1_classify_omega_3s_le3`](../lean/CollatzResearch/Doc15OmegaFourDivergentAndDeepRepunits.lean)

1. **Unconditional lower bound:** For EVERY integer $s \ge 5$,
   $$\omega(3^s) \;\ge\; 4.$$
2. **Exact classification across all $\mathbb{N}$:**
   $$\omega(3^s) \;\le\; 3 \qquad \Longleftrightarrow \qquad s \in \{0,\; 1,\; 2,\; 4\}.$$

**Proof.** For odd $s \ge 5$, Theorem 8.2(3) already proves $\omega(3^s) \ge 4$. Suppose now $s = 2m \ge 6$ ($m \ge 3$) is even and $\omega(3^{2m}) \le 3$. By Theorem 8.2(2), $\omega(3^{2m}) = 3$. Since $3^{2m}$ is odd, `popcount_eq_three_of_odd` writes:
$$3^{2m} = 2^a + 2^b + 1 \qquad (1 \le b < a).$$
1. **Mod-$3$ parity lock:** Modulo $3$, $2^a + 2^b + 1 \equiv 0 \pmod 3$. Since $2^x \equiv 1 \pmod 3$ for even $x$ and $2 \pmod 3$ for odd $x$, the ONLY solution is $a$ even ($a = 2\alpha$) and $b$ even!
2. **LTE bound on $2^b$:** Since $2^b \mid (2^a + 2^b) = 3^{2m} - 1$, Lifting The Exponent (`v2_three_pow_even_sub_one`) gives $b \le \nu_2(3^{2m} - 1) = \nu_2(m) + 3$, hence
   $$2^b \;\le\; 8 \cdot 2^{\nu_2(m)} \;\le\; 8m.$$
3. **Difference-of-squares contradiction:** Since $(3^m)^2 = 3^{2m} = (2^\alpha)^2 + 2^b + 1 > (2^\alpha)^2$, we have $3^m - 2^\alpha \ge 1$, so:
   $$3^m \;<\; 3^m + 2^\alpha \;\le\; (3^m - 2^\alpha)(3^m + 2^\alpha) \;=\; 3^{2m} - 2^{2\alpha} \;=\; 2^b + 1 \;\le\; 8m + 1.$$
   This directly contradicts $8m + 1 < 3^m$ (which holds for all $m \ge 3$, base $25 < 27$)! Checking $s \in \{0, 1, 2, 3, 4\}$ directly ($\omega(3^s) = 1, 2, 2, 4, 3$) yields the exact classification. $\square$

---

## 2. Sharp $> 63.09\%$ Divergent-Orbit Density, Even-Halving Ceiling & Dual-Shadow Dichotomy

Using our 192-bit proof-carrying trace verifier (Theorem 13.1), we tighten Theorem 11.2's $> 63\%$ floor to **$> 63.09\%$** — within **$0.00003$** of the exact asymptotic lower limit $\log_3 2 \approx 0.63092975$ — and establish the exact **Dual-Shadow Dichotomy** governing every dominated divergent orbit.

### Theorem 15.2 ($> 63.09\%$ Odd-Step Floor, Even-Halving Ceiling & Dual-Shadow Dichotomy)

*Lean 4 verification:* [`theorem_15_2_general_density_floor`](../lean/CollatzResearch/Doc15OmegaFourDivergentAndDeepRepunits.lean), [`floor100k_6309_cert`](../lean/CollatzResearch/Doc15OmegaFourDivergentAndDeepRepunits.lean), [`theorem_15_2_divergent_gt_63_09_percent`](../lean/CollatzResearch/Doc15OmegaFourDivergentAndDeepRepunits.lean), [`theorem_15_2_even_halving_ceiling`](../lean/CollatzResearch/Doc15OmegaFourDivergentAndDeepRepunits.lean), [`theorem_15_2_dual_shadow_dichotomy`](../lean/CollatzResearch/Doc15OmegaFourDivergentAndDeepRepunits.lean)

1. **General Rational Density Floor:** Whenever $(3M + 1)^p < 2^q M^p$ ($M \ge 1$), every non-decreasing orbit segment of length $q r$ ($r \ge 1$, $x \le T^{(q r)}(x)$) staying $\ge M$ throughout satisfies $p r < K_{q r}(x)$.
2. **Sharp $> 63.09\%$ Floor (`M = 100,000`):** Via zero-axiom trace certification of $300{,}001^{6309} < 2^{10{,}000} \cdot 100{,}000^{6309}$, every non-decreasing segment of length $10{,}000 r$ staying $\ge 100{,}000$ throughout satisfies:
   $$K_{10{,}000 r}(x) \;>\; 6309 r \qquad \left(\frac{K}{n} > 0.6309,\text{ vs. } \log_3 2 \approx 0.630930\right).$$
3. **Exact Even-Halving Ceiling:** Letting $E_n = n - K_n(x)$ be the count of even halving steps in $[0, n)$, any non-decreasing segment staying $\ge M$ satisfies:
   $$2^{E_n} \cdot (2M)^{K_n} \;\le\; (3M + 1)^{K_n} \qquad \left(\text{so } \frac{E_n}{K_n} \le \log_2\!\left(\frac{3 + 1/M}{2}\right) \to \log_2(3/2) \approx 0.585\right).$$
4. **Exact Dual-Shadow Dichotomy:** For ANY dominated orbit ($\forall M,\; q \cdot 2^M T^{(M)}(x) < p \cdot 3^{K_M(x)}$), **EITHER**:
   - the shadow residual $\Delta_M = \frac{R_M}{q \cdot 2^M}$ is **unbounded** ($\forall B,\; \exists M,\; \Delta_M > B$), **OR**
   - there exists a **uniform finite ceiling $B$** such that EVERY consecutive even-halving run of length $\ell$ anywhere along the entire infinite orbit satisfies **$2^\ell < B$** forever!

**Proof.** Parts (1)–(3) follow directly from Theorem 11.2(a) and Theorem 13.1(e). Part (4) combines classical negation of unboundedness ($\exists B, \forall M, R_M \le B \cdot q \cdot 2^M$) with Theorem 8.3(3) (peak halving amplification $2^\ell \cdot q \cdot 2^N < R_N$). $\square$

---

## 3. Ultra-Deep Universal $2$-Adic Post-Peak Collapse ($N \le 255$, $u \in \{1, 3, 5\}$)

Extending Theorem 11.3 via our millisecond-fast modular quadratic recurrence `postDecayMod`, we prove simultaneous uniform post-peak collapse up to **$N = 255$ shortened steps** across THREE distinct infinite paired repunit families $2^{2^a u} - 1$ and $2^{2^a u - 1} - 1$ ($u \in \{1, 3, 5\}$), reaching guaranteed collapse factors exceeding **$5.70 \times 10^{24}\times$ (5.7 septillion-fold)**!

### Theorem 15.3 (General Odd–Even Pairing Arrival & Ultra-Deep Universal Repunit Collapse)

*Lean 4 verification:* [`theorem_15_3_general_u_paired_repunits`](../lean/CollatzResearch/Doc15OmegaFourDivergentAndDeepRepunits.lean), [`theorem_15_3_ultra_deep_repunit_collapse`](../lean/CollatzResearch/Doc15OmegaFourDivergentAndDeepRepunits.lean)

1. **General Pairing Arrival:** For EVERY odd $u \ge 1$ and EVERY $a \ge 2$, BOTH the odd repunit $2^{2^a u - 1} - 1$ AND the even repunit $2^{2^a u} - 1$ coalesce at odd step $2^a u$ onto $X_a(u) = (3^{2^a u} - 1) / 2^{a + 2}$.
2. **Simultaneous Kernel-Verified Post-Peak Collapses (`2^N * T^[N](X_a(u)) < 3^K * X_a(u) + 3^K * 2^N`):**

| Family $u$ | Prefix $N$ | Valid for ALL $a \ge$ | Exact Odd Steps $K$ | Guaranteed Collapse Factor $2^N / 3^K$ |
|---:|---:|---:|---:|---:|
| $u = 1$ ($2^{2^a} - 1, 2^{2^a-1} - 1$) | $127$ | $126$ | $66$ | **$> 5.50 \times 10^6\times$** |
| $u = 1$ ($2^{2^a} - 1, 2^{2^a-1} - 1$) | **$255$** | **$254$** | **$135$** | **$> 2.24 \times 10^{12}\times$ (2.24 trillion-fold!)** |
| $u = 3$ ($2^{3\cdot 2^a} - 1, 2^{3\cdot 2^a - 1} - 1$) | $63$ | $62$ | $20$ | **$> 2.64 \times 10^9\times$** |
| $u = 3$ ($2^{3\cdot 2^a} - 1, 2^{3\cdot 2^a - 1} - 1$) | $127$ | $126$ | $47$ | **$> 6.39 \times 10^{15}\times$** |
| $u = 3$ ($2^{3\cdot 2^a} - 1, 2^{3\cdot 2^a - 1} - 1$) | **$255$** | **$254$** | **$109$** | **$> 5.70 \times 10^{24}\times$ (5.7 septillion-fold!)** |
| $u = 5$ ($2^{5\cdot 2^a} - 1, 2^{5\cdot 2^a - 1} - 1$) | **$255$** | **$254$** | **$121$** | **$> 1.07 \times 10^{19}\times$ (10.7 quintillion-fold!)** |

**Proof.** Part (1) combines Theorem 3.6 with `postDecayOdd_eq_oddPart`. Part (2) applies Theorem 11.3(1) (`theorem_11_3_repunit_uniform_parity_lock`) with the six zero-axiom `decide` evaluations `log2_3_u1_N127`, `log2_3_u1_N255`, `log2_3_u3_N63`, `log2_3_u3_N127`, `log2_3_u3_N255`, and `log2_3_u5_N255` (each executing in ~1 ms). $\square$

Reproducible via `PYTHONPATH=src python3 -m collatz_research.cli deep-repunits` or `experiments/frontier_study.py deep-repunits`.
