# Monograph 32: Exact Affine Drift Envelope, Floor-Free $2$-Adic Contraction Density, $3$-Adic Reverse-Tree Ergodicity & Peak/Valley Mod-12 Classification

> **Status:** 100% Unconditional, Machine-Verified in Pure Zero-Mathlib Lean 4 ([`Doc32AffineDriftContractionDensityAndPeakLaw.lean`](../lean/CollatzResearch/Doc32AffineDriftContractionDensityAndPeakLaw.lean), 958 lines, 4 kernel-audited theorems, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO LMN, ZERO Barina).

---

## Executive Summary

Monograph 32 attacks both halves of the remaining Collatz frontier (intermediate-entropy divergent orbits and arbitrary-$m$ cycles) from **four** complementary 100% unconditional angles:

1. **Exact Affine Drift Envelope & Floor-Free Strict Descent (Theorem 32.1):** Proves the exact parity-determined affine identity $2^L T^L(x) = 3^K x + E(x, L)$ together with its sharp extremal envelope
   $$3^K - 2^K \le E(x, L) \le 2^{L - K}(3^K - 2^K),$$
   yielding **floor-free strict descent** $T^L(x) < x$ (with ZERO floor hypothesis on intermediate states $x_1, \dots, x_{L-1}$) whenever $3^K < 2^L$ and $(2^L - 3^K) x > 2^{L - K}(3^K - 2^K)$, AND the universal cycle altitude sandwich $3^K - 2^K \le (2^L - 3^K) x \le 2^{L - K}(3^K - 2^K)$.
2. **Floor-Free $2$-Adic Contraction Density with Sharp $2^{-(42/845)L}$ Decay (Theorem 32.2):** Proves exact $2$-adic cylinder invariance of parity masks and shows that across all $2^{65m}$ residue classes modulo $2^{65m}$, the count $Q$ of non-contracting cylinders ($\mathrm{odd}(r, 65m) \ge 41m$) satisfies
   $$Q^{13} \cdot 2^{42m} < (2^{65m})^{13} \qquad \left(\frac{Q}{2^L} < 2^{-(42/845) L} \approx 2^{-0.049704 L}\right),$$
   and every good residue class forces **floor-free strict descent** $T^{65m}(x) < x$ for all $x$ above a single-point threshold.
3. **$3$-Adic Reverse-Tree Full-Cycle Ergodicity on $4x + 1$ Rays (Theorem 32.3):** Proves that along every Syracuse preimage ray $x_k = f^k(x_0)$ ($f(z) = 4z + 1$), $x_3 \equiv x_0 + 3 \pmod 9$, $x_9 \equiv x_0 \pmod 9$, the 9 consecutive residues $x_0, \dots, x_8 \bmod 9$ are **pairwise distinct** (visiting every residue $\bmod 9$ exactly once!), and for every $r \ge 1$, $3^r \mid (f^{3^r}(x_0) - x_0)$ via pure-$\mathbb{N}$ $3$-adic Lifting the Exponent ($4^{3^r} \equiv 1 \pmod{3^{r+1}}$).
4. **Exact Peak Mod-12 & Valley Classification on Syracuse Orbits & Cycles (Theorem 32.4):** Proves that:
   - Every odd $y > 1$ with $y \equiv 1 \pmod 3$ has **ZERO smaller odd Syracuse preimages** (every arrival is a strict descent $x > y$);
   - Every odd $y$ with $y \equiv 2 \pmod 3$ has **at most one smaller odd preimage**, namely $x = (2y - 1)/3$ with $e = 1$;
   - **Every odd local maximum (peak) $y > 1$** of ANY Syracuse orbit or cycle MUST satisfy **$y \equiv 5 \pmod{12}$**, $e_1 = 1$, $e_2 \ge 2$, and $x = (2y - 1)/3$;
   - **Every odd local minimum (valley) $y > 1$** MUST satisfy **$y \equiv 7 \text{ or } 11 \pmod{12}$**, $e_1 \ge 2$, and $e_2 = 1$.

---

## 1. Theorem 32.1 — Exact Affine Drift Envelope & Floor-Free Strict Descent

Define `collatzDrift x L` recursively along `collatzShort` ($T$):
$$E(x, 0) = 0, \qquad E(x, L + 1) = \begin{cases} 3 E(x, L) + 2^L & \text{if } T^L(x) \text{ is odd}, \\ E(x, L) & \text{if } T^L(x) \text{ is even}. \end{cases}$$

**Theorem 32.1** ([`theorem_32_1_exact_collatz_affine_drift_envelope`](../lean/CollatzResearch/Doc32AffineDriftContractionDensityAndPeakLaw.lean)):
For EVERY $x, L \in \mathbb{N}$, letting $K = \mathrm{shortOddCount}(x, L)$:
1. $2^L T^L(x) = 3^K x + E(x, L)$.
2. **Sharp Lower Envelope:** $3^K - 2^K \le E(x, L)$ (equality when all $K$ odd steps occur first).
3. **Sharp Upper Envelope:** $E(x, L) \le 2^{L - K}(3^K - 2^K)$ (equality when all $K$ odd steps occur last).
4. **Floor-Free Strict Descent:** If $3^K < 2^L$ and $2^{L - K}(3^K - 2^K) < (2^L - 3^K) x$, then $T^L(x) < x$ with **no floor assumption on intermediate states**.
5. **Universal Cycle Altitude Envelope:** If $T^L(x) = x$, then $3^K - 2^K \le (2^L - 3^K) x \le 2^{L - K}(3^K - 2^K)$.

---

## 2. Theorem 32.2 — Floor-Free $2$-Adic Contraction Density

**Theorem 32.2** ([`theorem_32_2_floor_free_2adic_contraction_density`](../lean/CollatzResearch/Doc32AffineDriftContractionDensityAndPeakLaw.lean)):
1. **Exact $2$-Adic Cylinder Invariance:** $x \equiv y \pmod{2^L}$ implies identical length-$L$ parity masks and odd-step counts.
2. **Sharp Exponential Decay of Bad Cylinders:** For every $m \ge 1$, letting $Q$ be the number of residue classes $r < 2^{65m}$ with $\mathrm{shortOddCount}(r, 65m) \ge 41m$,
   $$Q^{13} \cdot 2^{42m} < (2^{65m})^{13}.$$
   Thus the fraction of non-contracting $2$-adic cylinders decays strictly faster than $2^{-(42/845) L} \approx 2^{-0.049704 L}$.
3. **Floor-Free Strict Descent on Every Good Cylinder:** Every good residue class $r$ ($\mathrm{shortOddCount}(r, 65m) < 41m$) forces $T^{65m}(x) < x$ for every $x \equiv r \pmod{2^{65m}}$ with $2^{65m} \cdot 3^{41m} < (2^{65m} - 3^{41m}) x$.

---

## 3. Theorem 32.3 — $3$-Adic Reverse-Tree Full-Cycle Ergodicity

**Theorem 32.3** ([`theorem_32_3_reverse_tree_3adic_full_cycle_ergodicity`](../lean/CollatzResearch/Doc32AffineDriftContractionDensityAndPeakLaw.lean)):
Along every $4x + 1$ preimage ray $x_k = f^k(x_0)$:
1. $x_3 \equiv x_0 + 3 \pmod 9$ and $x_9 \equiv x_0 \pmod 9$.
2. For all $0 \le i, j < 9$, $x_i \equiv x_j \pmod 9 \implies i = j$ (exact period-9 single-cycle ergodicity on $\mathbb{Z}/9\mathbb{Z}$).
3. For every $r \ge 1$, $3^r \mid (f^{3^r}(x_0) - x_0)$ (proved via $4^{3^r} \equiv 1 \pmod{3^{r+1}}$).

---

## 4. Theorem 32.4 — Exact Peak Mod-12 & Valley Classification

**Theorem 32.4** ([`theorem_32_4_exact_peak_mod12_and_valley_classification`](../lean/CollatzResearch/Doc32AffineDriftContractionDensityAndPeakLaw.lean)):
For odd positive integers $x, y, z$ with $3x + 1 = 2^{e_1} y$ and $3y + 1 = 2^{e_2} z$:
1. If $y > 1$ and $y \equiv 1 \pmod 3$, then $y < x$ (zero smaller odd Syracuse preimages).
2. If $y \equiv 2 \pmod 3$ and $x < y$, then $e_1 = 1$ and $x = (2y - 1)/3$.
3. **Peak Law:** If $y > 1$, $x < y$, and $z < y$, then **$y \equiv 5 \pmod{12}$**, $e_1 = 1$, $e_2 \ge 2$, and $x = (2y - 1)/3$.
4. **Valley Law:** If $y > 1$, $y < x$, and $y < z$, then **$y \equiv 7 \text{ or } 11 \pmod{12}$**, $e_1 \ge 2$, and $e_2 = 1$.

---

## 5. Verification & Reproducibility

- **Lean 4 Kernel Audit:** `cd lean && lake build CollatzResearch.Doc32AffineDriftContractionDensityAndPeakLaw CollatzResearch.AxiomAudit` (115/115 jobs, 0 errors, 266 audited theorems, `CLEAN_AXIOMS`).
- **Python CLI:** `PYTHONPATH=src python3 -m collatz_research.cli affine-peaks`
- **Frontier Study 29:** `PYTHONPATH=src python3 experiments/frontier_study.py affine-peaks`
- **Unit Test Suite:** `PYTHONPATH=src python3 -m unittest discover -s tests -p "test_*.py" -v` (64/64 tests passing).
