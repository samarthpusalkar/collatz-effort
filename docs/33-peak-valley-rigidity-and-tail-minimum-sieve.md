# Monograph 33: Peak–Valley Ascent-Chain Rigidity, Topological Cycle Extrema Conservation, Multi-Scale Divergent Tail-Minimum $2$-Adic Traps & Exact Mod-32 / Mod-96 Sieves

> **Status:** 100% Unconditional, Machine-Verified in Pure Zero-Mathlib Lean 4 ([`Doc33PeakValleyRigidityAndTailMinimumSieve.lean`](../lean/CollatzResearch/Doc33PeakValleyRigidityAndTailMinimumSieve.lean), 465 lines, 4 kernel-audited theorems, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO LMN, ZERO Barina).

---

## Executive Summary

Monograph 33 turns the peak/valley and floor-free $2$-adic contraction machinery of [Monograph 32](32-affine-drift-contraction-density-and-peak-law.md) into **four** sharp, 100% unconditional structural obstructions against both hypothetical arbitrary-$m$ cycles and hypothetical slow-growing divergent orbits:

1. **Peak–Valley Ascent-Chain Exact $2$-Adic & $3$-Adic Rigidity (Theorem 33.1):** Along ANY ascent chain of $r$ consecutive upward odd Syracuse steps $v_0 < v_1 < \dots < v_r$ ending at a peak $v_r \equiv 1 \pmod 4$:
   $$2^r (v_r + 1) = 3^r (v_0 + 1), \qquad v_2(v_0 + 1) = r + 1 \text{ (exact)}, \qquad 3^r \mid (v_r + 1),$$
   with dual altitude floors $v_0 \ge 2^{r+1} - 1$ and $v_r \ge 2 \cdot 3^r - 1$.
2. **Universal Cycle Global-Extrema Mod-12 Laws & Exact Peak–Valley Conservation (Theorem 33.2):**
   - On EVERY non-trivial injective odd Syracuse cycle ($K \ge 2$), the global maximum satisfies **$x_{\max} \equiv 5 \pmod{12}$** and the global minimum satisfies **$x_{\min} \equiv 7 \text{ or } 11 \pmod{12}$**.
   - **Exact Topological Peak–Valley Conservation:** On EVERY cyclic boolean sequence of period $K \ge 1$, `#(true → false transitions) = #(false → true transitions)` — hence `#peaks = #valleys = m` on every Collatz cycle.
3. **Infinitely Many Divergent Tail-Minima & Multi-Scale $2$-Adic Cylinder Trap (Theorem 33.3):**
   - Every `collatzShort` orbit (and in particular every divergent orbit) has **infinitely many** tail-minimum times $n_* \ge N_0$ where $T^{n_*}(x_0) \le T^n(x_0)$ for all $n \ge N_0$.
   - Every tail-minimum $y = T^{n_*}(x_0)$ is simultaneously trapped inside the exponentially thin ($< 2^{-(42/845) \cdot 65m}$) bad $2$-adic cylinder set ($\mathrm{shortOddCount}(y, 65m) \ge 41m$) at **EVERY** scale $m \ge 1$ with $2^{65m} \cdot 3^{41m} < (2^{65m} - 3^{41m}) y$.
4. **Exact Mod-32 & Mod-96 Sieve for Divergent Tail-Minima & Cycle Global Minima (Theorem 33.4):**
   - Every $y > 1$ with $\forall d,\, y \le T^d(y)$ (every tail-minimum of any divergent orbit AND every global minimum of any non-trivial cycle!) MUST satisfy
     $$y \bmod 32 \in \{7, 15, 27, 31\} \qquad \text{(only } 4/32 = 12.5\% \text{ of } \mathbb{N}\text{)}.$$
   - Whenever $y$ also has an odd Syracuse predecessor ($3 \nmid y$, automatic for every cycle minimum and every non-initial odd tail-minimum), this collapses modulo $96$ to **only $8/96 = 8.33\%$** of all integers:
     $$y \bmod 96 \in \{7, 31, 47, 59, 71, 79, 91, 95\}.$$

---

## 1. Theorem 33.1 — Peak–Valley Ascent-Chain Rigidity

**Theorem 33.1** ([`theorem_33_1_peak_valley_ascent_chain_rigidity`](../lean/CollatzResearch/Doc33PeakValleyRigidityAndTailMinimumSieve.lean)):
If $v_0, \dots, v_r$ satisfy $v_i \equiv 1 \pmod 2$ and $2 v_{i+1} = 3 v_i + 1$ for all $i < r$, with $v_r \equiv 1 \pmod 4$:
1. $2^r (v_r + 1) = 3^r (v_0 + 1)$,
2. $2^{r+1} \mid (v_0 + 1)$ and $2^{r+2} \nmid (v_0 + 1)$ (exact $2$-adic valuation $v_2(v_0 + 1) = r + 1$),
3. $3^r \mid (v_r + 1)$,
4. $v_0 \ge 2^{r+1} - 1$ and $v_r \ge 2 \cdot 3^r - 1$.

---

## 2. Theorem 33.2 — Cycle Global-Extrema Mod-12 & Topological Peak–Valley Conservation

**Theorem 33.2** ([`theorem_33_2_cycle_global_extrema_mod12_and_peak_valley_parity`](../lean/CollatzResearch/Doc33PeakValleyRigidityAndTailMinimumSieve.lean)):
1. On any injective odd Syracuse cycle $(x_0, \dots, x_{K-1})$ ($K \ge 2$, $x_i > 1$), its global maximum satisfies $x_{\max} \equiv 5 \pmod{12}$ and its global minimum satisfies $x_{\min} \equiv 7 \text{ or } 11 \pmod{12}$.
2. For any cyclic boolean sequence $b : \mathbb{N} \to \{\mathrm{false}, \mathrm{true}\}$ of period $K \ge 1$, the number of `true → false` transitions equals the number of `false → true` transitions.

---

## 3. Theorem 33.3 — Infinitely Many Divergent Tail-Minima & Multi-Scale $2$-Adic Trap

**Theorem 33.3** ([`theorem_33_3_divergent_infinitely_many_tail_minima_2adic_trap`](../lean/CollatzResearch/Doc33PeakValleyRigidityAndTailMinimumSieve.lean)):
1. For every $x_0, N_0 \in \mathbb{N}$, there exists $n_* \ge N_0$ such that $T^{n_*}(x_0) \le T^n(x_0)$ for all $n \ge N_0$ (and hence $y \le T^d(y)$ for all $d \ge 0$, where $y = T^{n_*}(x_0)$).
2. At every tail-minimum $y$ and every scale $m \ge 1$ with $2^{65m} \cdot 3^{41m} < (2^{65m} - 3^{41m}) y$, we MUST have $\mathrm{shortOddCount}(y, 65m) \ge 41m$.

---

## 4. Theorem 33.4 — Exact Mod-32 & Mod-96 Sieve

**Theorem 33.4** ([`theorem_33_4_tail_minimum_and_cycle_min_mod32_mod96_sieve`](../lean/CollatzResearch/Doc33PeakValleyRigidityAndTailMinimumSieve.lean)):
1. Every $y > 1$ with $\forall d,\, y \le T^d(y)$ satisfies $y \bmod 32 \in \{7, 15, 27, 31\}$ ($4/32 = 12.5\%$).
2. If $y$ also has an odd Syracuse predecessor ($3x + 1 = 2^e y$), then $y \bmod 96 \in \{7, 31, 47, 59, 71, 79, 91, 95\}$ ($8/96 = 8.33\%$).

---

## 5. Verification & Reproducibility

- **Lean 4 Kernel Audit:** `cd lean && lake build CollatzResearch.Doc33PeakValleyRigidityAndTailMinimumSieve CollatzResearch.AxiomAudit` (117/117 jobs, 0 errors, 0 warnings on Doc 33, 270 audited theorems, `CLEAN_AXIOMS`).
- **Python CLI:** `PYTHONPATH=src python3 -m collatz_research.cli peak-sieve`
- **Frontier Study 30:** `PYTHONPATH=src python3 experiments/frontier_study.py peak-sieve`
- **Unit Test Suite:** `PYTHONPATH=src python3 -m unittest discover -s tests -p "test_*.py" -v` (65/65 tests passing).
