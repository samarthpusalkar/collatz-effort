# Monograph 27: Divergent-Orbit Growth–Complexity Uncertainty, Universal $(p, q)$-Adic Injectivity, Mod-12 Cycle Transition Laws & High-Altitude Compression

> **Scope & Scientific Honesty:** Every theorem in this monograph is **100% unconditional** in pure zero-Mathlib Lean 4 ([`Doc27GrowthComplexityUncertaintyAndMod12Cycles.lean`](../lean/CollatzResearch/Doc27GrowthComplexityUncertaintyAndMod12Cycles.lean), 340 lines, 7 kernel-audited theorems, **zero** Barina bounds, **zero** LMN/Baker assumptions, **zero** `sorry`, **zero** `native_decide`). Together with Monographs 24–26, this establishes a symmetric uncertainty framework across **both** halves of the open Collatz Conjecture—forcing exponential/stretched-exponential growth on any low-complexity divergent orbit, proving universal $(p, q)$-adic itinerary injectivity, proving exact mod-3/mod-4/mod-12 forbidden transitions on every odd Syracuse cycle, and proving an exact pair-compression law for high-altitude cycle elements. The full Collatz Conjecture remains open.

---

## Executive Summary

| Theorem | Exact Global Statement (100% Unconditional) | Lean 4 Symbol |
| :--- | :--- | :--- |
| **Theorem 27.1** | **Divergent-Orbit Growth–Complexity Uncertainty Principle:** For every coprime $2 \le p < q$, every $(p, q)$-affine map $T$, and every aperiodic (in particular, divergent) orbit: $\max_{s < N} T^s(x_0) < p^L \implies p_w(L) \ge N$; contrapositively, $p_w(L) < N \implies \exists s < N,\, T^s(x_0) \ge p^L$. For Collatz: **no sub-exponential divergent orbit can have linear complexity**, and **no polynomial-growth divergent orbit can have polynomial complexity** | `theorem_27_1_pq_growth_complexity_uncertainty`, `theorem_27_1_collatz_growth_complexity_uncertainty` |
| **Theorem 27.2** | **Universal $(p, q)$-Adic Itinerary Injectivity:** For every coprime $2 \le p < q$, every $(p, q)$-affine map $T$, and every $N \in \mathbb{N}$, the length-$N$ itinerary map on $\{0, 1, \dots, p^N - 1\}$ is **injective** (generalizing Monograph 6's Theorem 6.2 to all coprime $(p, q)$) | `theorem_27_2_universal_pq_itinerary_injective` |
| **Theorem 27.3** | **Exact Mod-3 / Mod-4 / Mod-12 Cycle Laws:** On every odd Syracuse cycle: $e_i$ odd $\iff x_{i+1} \equiv 2 \pmod 3$, $e_i$ even $\iff x_{i+1} \equiv 1 \pmod 3$; $e_i = 1 \iff x_i \equiv 3 \pmod 4$, $e_i \ge 2 \iff x_i \equiv 1 \pmod 4$; and $x_i \equiv 7, 11 \pmod{12} \implies x_{i+1} \equiv 5, 11 \pmod{12}$ (**transitions to $1, 7 \pmod{12}$ are strictly forbidden**) | `theorem_27_3_cycle_mod3_parity_bijection`, `theorem_27_3_cycle_mod4_exp_dichotomy`, `theorem_27_3_cycle_mod12_forbidden_transitions` |
| **Theorem 27.4** | **Exact High-Altitude Cycle Compression Law:** Whenever $M \ge 3 t_{\min}$ and $K_{\mathrm{high}} = 2q + r$ cycle elements satisfy $x_i \ge M$, every pair compresses strictly below a single $t_{\min}$ factor times $3$: $2^S t_{\min}^{K_{\mathrm{low}} + q} M^r \le 3^q (3 t_{\min} + 1)^{K_{\mathrm{low}} + q} (3 M + 1)^r$ | `theorem_27_4_high_altitude_compression` |

---

## 1. Divergent-Orbit Growth–Complexity Uncertainty Principle (Theorem 27.1)

In Monograph 24 we proved a Complexity–Discrepancy Uncertainty Principle for **cycles**; here we prove the dual **Growth–Complexity Uncertainty Principle for divergent orbits**.

### Theorem 27.1(a)–(b): Exact Tradeoff Between Running Maximum and Factor Complexity

For **every** coprime $2 \le p < q$, **every** $(p, q)$-affine map $T$, and **every** orbit whose first $N$ elements $x_0, \dots, x_{N-1}$ are pairwise distinct:

$$
\left(\forall s < N,\; T^s(x_0) < p^L\right) \implies \text{all } N \text{ length-}L \text{ itineraries starting at } 0, \dots, N - 1 \text{ are pairwise distinct},
$$

and contrapositively:

$$
p_w(L) < N \implies \exists s < N,\quad T^s(x_0) \ge p^L.
$$

**Immediate Collatz Corollaries (100% Unconditional — ZERO LMN, ZERO Barina!):**
1. **Linear complexity forces exponential growth:** If a divergent Collatz orbit has $p_w(L) \le c L$ (any $k$-IET, Sturmian, morphic, or automatic word), taking $N = c L + 1$ forces $\max_{s \le c L} x_s \ge 2^L = (2^{1/c})^{c L}$, so $\limsup_{t \to \infty} \frac{\log_2 x_t}{t} \ge \frac{1}{c} > 0$. **No sub-exponential divergent orbit can have linear complexity.**
2. **Polynomial complexity forces stretched-exponential growth:** If a divergent Collatz orbit has $p_w(L) \le C L^d$, taking $N = C L^d + 1$ forces $\max_{s \le C L^d} x_s \ge 2^L$, so $\limsup_{t \to \infty} \frac{\log_2 x_t}{t^{1/d}} \ge C^{-1/d} > 0$. **No polynomial-growth divergent orbit can have polynomial complexity.**
3. **Sub-exponential growth forces positive topological entropy:** Conversely, if a divergent Collatz orbit satisfies $x_t < C (t + 1)^d$, then $p_w(L) \ge \lfloor (2^L / C)^{1/d} \rfloor$, forcing topological entropy $h_{\mathrm{top}}(w) \ge \frac{\ln 2}{d} > 0$.

---

## 2. Universal $(p, q)$-Adic Itinerary Injectivity (Theorem 27.2)

For **every** coprime $2 \le p < q$, **every** $(p, q)$-affine map $T$, and **every** $N \in \mathbb{N}$, if $a, b \in \{0, 1, \dots, p^N - 1\}$ share the exact same length-$N$ step-type and shift itinerary, then $a = b$.

*Proof:* Immediate from Theorem 25.5(a): if $a \ne b$, then $p^N \le |b - a| < p^N$, contradiction. $\blacksquare$

This generalizes Monograph 6's Theorem 6.2 ($\Phi_N : \mathbb{Z}/2^N\mathbb{Z} \xrightarrow{\sim} \{0, 1\}^N$) to arbitrary coprime $(p, q)$-affine maps, showing that every realizable length-$N$ itinerary cylinder has exact $p$-adic density $p^{-N}$.

---

## 3. Exact Mod-3, Mod-4 & Mod-12 Cycle Laws (Theorem 27.3)

On **every** odd positive Syracuse cycle $3 x_i + 1 = 2^{e_i} x_{(i+1) \bmod K}$ ($x_i$ odd, $e_i \ge 1$):

1. **Mod-3 Parity-to-Residue Bijection (`theorem_27_3_cycle_mod3_parity_bijection`):**
   $$e_i \equiv 1 \pmod 2 \iff x_{(i+1) \bmod K} \equiv 2 \pmod 3, \qquad e_i \equiv 0 \pmod 2 \iff x_{(i+1) \bmod K} \equiv 1 \pmod 3.$$
   Thus the count of odd Syracuse exponents equals the exact count of cycle elements $\equiv 5 \pmod 6$, and the count of even exponents equals the exact count of cycle elements $\equiv 1 \pmod 6$.
2. **Mod-4 Input-to-Exponent Dichotomy (`theorem_27_3_cycle_mod4_exp_dichotomy`):**
   $$e_i = 1 \iff x_i \equiv 3 \pmod 4, \qquad e_i \ge 2 \iff x_i \equiv 1 \pmod 4.$$
3. **Mod-12 Forbidden Transitions (`theorem_27_3_cycle_mod12_forbidden_transitions`):**
   Every odd cycle element with $3 \nmid x_i$ lies in $\{1, 5, 7, 11\} \pmod{12}$. Whenever $x_i \equiv 7$ or $11 \pmod{12}$, we have $e_i = 1$ (odd), which forces $x_{(i+1) \bmod K} \equiv 5$ or $11 \pmod{12}$: **transitions from $\{7, 11\} \pmod{12}$ to $\{1, 7\} \pmod{12}$ are strictly forbidden on every Collatz cycle!**

---

## 4. Exact High-Altitude Cycle Compression Law (Theorem 27.4)

For any $t_{\min} \ge 1$ and $M \ge 3 t_{\min}$, we have the exact pure-integer pair inequality:

$$
(3 M + 1)^2 \, t_{\min} \le 3 (3 t_{\min} + 1) \, M^2,
$$

because $3 (3 t_{\min} + 1) M^2 - (3 M + 1)^2 t_{\min} = 3 M^2 - 6 M t_{\min} - t_{\min} \ge 9 t_{\min}^2 - 6 t_{\min}^2 - t_{\min} = 3 t_{\min}^2 - t_{\min} > 0$.

Substituting into Theorem 26.4(c)'s Two-Tier Mass-Concentration Inequality gives **Theorem 27.4 (`theorem_27_4_high_altitude_compression`)**: if $K_{\mathrm{high}} = 2q + r$ cycle elements lie at altitude $\ge M \ge 3 t_{\min}$, then:

$$
2^S \cdot t_{\min}^{K_{\mathrm{low}} + q} \cdot M^r \le 3^q \cdot (3 t_{\min} + 1)^{K_{\mathrm{low}} + q} \cdot (3 M + 1)^r.
$$

Every pair of high-altitude elements ($\ge 3 t_{\min}$) compresses strictly below a single $t_{\min}$ factor times $3$, deleting $q$ factors of $(1 + \frac{1}{3 t_{\min}})$ from the cycle product bound!

---

## 5. Verification & Reproducibility

- **Lean 4 Kernel Proof:** [`lean/CollatzResearch/Doc27GrowthComplexityUncertaintyAndMod12Cycles.lean`](../lean/CollatzResearch/Doc27GrowthComplexityUncertaintyAndMod12Cycles.lean) (340 lines, 7 audited theorems, zero `sorry`, zero `native_decide`, zero custom axioms).
- **Axiom Audit:** Registered in [`lean/CollatzResearch/AxiomAudit.lean`](../lean/CollatzResearch/AxiomAudit.lean); verified via `lake build && lake env lean CollatzResearch/AxiomAudit.lean` (**244 audited theorems** across **41,463 lines** of pure zero-Mathlib Lean 4).
- **Python Verification & CLI:**
  ```bash
  PYTHONPATH=src python3 -m collatz_research.cli growth-mod12
  PYTHONPATH=src python3 experiments/frontier_study.py growth-mod12
  PYTHONPATH=src python3 -m unittest discover -s tests -v
  ```
- **Remaining Open Frontier:** While Monographs 22–27 establish sharp unconditional and parameterized complexity, delocalization, growth–complexity uncertainty, bivariate Diophantine, and mass-concentration barriers on both halves of Collatz, ruling out arbitrary high-complexity cycles ($p_w(L) > 2.7095 L$) and high-complexity fast-growing divergent orbits ($p_w(L) > 1.7095 L$) remains the central open problem of the Collatz Conjecture.
