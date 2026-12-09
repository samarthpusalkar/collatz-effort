# 12. Arbitrary-$m$ Universal Cycle Bounds, Sign-Sensitivity & Master Collatz Equivalences

This monograph lifts our cycle exclusion machinery from fixed-$m$ cycles ([Monograph 9](09-universal-m-cycle-bounds-and-global-exclusions.md)) to **completely arbitrary non-trivial Collatz cycles of ANY structure and ANY number of local minima $m \ge 1$**, establishes exact Böhm–Sontacchi / Lagarias divisibility alongside a machine-verified **Sign & Constant Sensitivity Barrier**, and proves the **Four-Way Master Collatz Equivalence Theorem** unifying the framework (subsequently pushed dramatically further in [Monographs 13–16](16-cycle-denominator-arithmetic-mod24-and-21billion-digits.md)!).

Every theorem below is machine-verified with zero `sorry` and zero custom axioms in [`lean/CollatzResearch/Doc12ArbitraryCyclesAndEquivalences.lean`](../lean/CollatzResearch/Doc12ArbitraryCyclesAndEquivalences.lean) and computationally verified in [`src/collatz_research/phase_dynamics.py`](../src/collatz_research/phase_dynamics.py).

---

## 1. Universal Arbitrary-$m$ Cycle Length Bounds (Crandall 1978 / Eliahou 1993)

Monograph 9 ruled out all non-trivial $m$-cycles for $1 \le m \le 6$ globally by exploiting the fact that $m$ is bounded. What can be proved unconditionally — and under a computational verification floor — when **$m$ is completely unrestricted**?

Define `IsMinCycle tMin S` to mean a periodic orbit of the shortened Collatz map $T$ with period $S \ge 1$, $T^{(S)}(t_{\min}) = t_{\min}$, and global minimum element $t_{\min} \le T^{(j)}(t_{\min})$ for all $0 \le j < S$. For any non-trivial cycle ($t_{\min} \ge 2$), $t_{\min}$ must be odd (otherwise $t_{\min}/2 < t_{\min}$), so its odd-step count satisfies $K = K_S(t_{\min}) \ge 1$.

### Theorem 12.1 (Universal Arbitrary-$m$ Cycle Sandwich & Length Bounds)

*Lean 4 verification:* [`theorem_12_1_arbitrary_cycle_product_bound`](../lean/CollatzResearch/Doc12ArbitraryCyclesAndEquivalences.lean), [`theorem_12_1_unconditional_arbitrary_cycle_len_ge_94`](../lean/CollatzResearch/Doc12ArbitraryCyclesAndEquivalences.lean), [`theorem_12_1_eliahou_arbitrary_cycle_under_floor`](../lean/CollatzResearch/Doc12ArbitraryCyclesAndEquivalences.lean)

1. **Exact Arbitrary-$m$ Cycle Sandwich Inequality:** For EVERY non-trivial periodic orbit `IsMinCycle tMin S` ($t_{\min} \ge 2$, arbitrary $m \ge 1$) with $K = K_S(t_{\min})$:
   $$1 \le K, \qquad 3^K < 2^S, \qquad \text{and} \qquad 2^S (3 t_{\min})^K \;<\; 3^K (3 t_{\min} + 1)^K.$$
2. **Unconditional Arbitrary-$m$ Length Bound (0 hypotheses, 0 custom axioms):** EVERY non-trivial Collatz cycle of ANY structure MUST satisfy:
   $$K \;\ge\; 94 \qquad \text{and} \qquad S \;\ge\; 149 \qquad (\text{at least } K + S \ge \mathbf{243} \text{ standard Collatz steps!}).$$
3. **Eliahou-Type Arbitrary-$m$ Length Bound Under Computational Floor:** For EVERY non-trivial Collatz cycle of ANY structure whose minimum satisfies $t_{\min} \ge 1{,}085{,}000{,}000{,}000$ (a threshold more than $2.7 \times 10^8$ times smaller than Barina's verified $2^{68} \approx 2.95 \times 10^{20}$):
   $$K \;\ge\; \mathbf{301{,}739} \qquad \text{and} \qquad S \;\ge\; \mathbf{478{,}245} \qquad (\text{at least } K + S \ge \mathbf{779{,}984} \text{ standard Collatz steps!}).$$

**Proof.**
1. From `trajectory_equation`, $2^S t_{\min} = 3^K t_{\min} + B_S(t_{\min})$ where $B_S(t_{\min}) \ge 1$ since $j = 0$ is odd, forcing $3^K < 2^S$. Applying Theorem 11.2(1) with floor $M = t_{\min}$ and canceling $t_{\min} \ge 2$ yields $2^S t_{\min}^K \le (3 t_{\min} + 1)^K$. Strict inequality holds because equality would force $t_{\min} \mid (3 t_{\min} + 1)^K$, contradicting $\gcd(t_{\min}, 3 t_{\min} + 1) = 1$ for $t_{\min} \ge 2$! Multiplying both sides by $3^K$ gives $2^S (3 t_{\min})^K < 3^K (3 t_{\min} + 1)^K$.
2. By Theorem 9.3, $t_{\min} > 6000$, so $3 t_{\min} \ge 18{,}003$. Apply our Master Convergent-Margin Exclusion Lemma (Theorem 9.2(3)) with $m := K$, $t_{\min}^{\mathrm{eff}} := 3 t_{\min}$, and the continued-fraction convergent pair $(p_5/q_5 = 65/41,\; p_6/q_6 = 84/53)$ ($\det = 1$, $D = 87$, margin $88 \cdot 3^{41} < 87 \cdot 2^{65}$). For every $1 \le K \le 93 = q_5 + q_6 - 1$, $41(87 + K) \le 41 \cdot 180 = 7380 < 18{,}003 \le 3 t_{\min}$, yielding a contradiction! Hence $K \ge 94$. Since $2^{148} < 3^{94} \le 3^K < 2^S$, we deduce $S \ge 149$ (at least $94 + 149 = 243$ standard steps).
3. Repeat Theorem 9.2(3) with the 12th/13th convergent pair $(p_{13}/q_{13} = 301{,}994 / 190{,}537,\; p_{12}/q_{12} = 176{,}251 / 111{,}202)$ ($\det = 1$, $D = 2^{24}$). For every $1 \le K \le 301{,}738 = q_{12} + q_{13} - 1$, $190{,}537 (2^{24} + K) \le 3{,}254{,}173{,}299{,}418 < 3 \cdot 1{,}085{,}000{,}000{,}000 \le 3 t_{\min}$, excluding all $1 \le K \le 301{,}738$! Finally, the kernel-verified inequality $2^{478{,}244} < 3^{301{,}739}$ (`pow2_478244_lt_pow3_301739`, 0 axioms) forces $S \ge 478{,}245$ (at least $301{,}739 + 478{,}245 = 779{,}984$ standard Collatz steps). $\square$

---

## 2. Exact Periodic-Orbit Divisibility & The Sign/Constant Sensitivity Barrier

Why can Diophantine approximation bounds like Theorem 12.1 alone rule out *short* cycles of arbitrary $m$, yet NOT all arbitrary-$m$ cycles simultaneously? The exact divisibility criterion explains both the mechanism and its fundamental barrier.

### Theorem 12.2 (Exact Böhm–Sontacchi / Lagarias Divisibility & Sign/Constant Sensitivity)

*Lean 4 verification:* [`theorem_12_2_periodic_orbit_divisibility`](../lean/CollatzResearch/Doc12ArbitraryCyclesAndEquivalences.lean), [`theorem_12_2_sign_and_constant_sensitivity`](../lean/CollatzResearch/Doc12ArbitraryCyclesAndEquivalences.lean)

1. **Exact Periodic-Orbit Divisibility Criterion:** For any $x \ge 1$ and $S \ge 1$ with $B_S(x) = \mathrm{trajShift}_S(x) \ge 1$ and $K = K_S(x)$:
   $$T^{(S)}(x) = x \qquad \Longleftrightarrow \qquad 3^K < 2^S \;\;\text{and}\;\; \big(2^S - 3^K\big) \cdot x = B_S(x).$$
2. **Machine-Verified Sign & Constant Sensitivity Barrier:** Modifying ONLY the sign (`3n - 1`, exact mirror of $3n + 1$ on $\mathbb{Z}^-$) or ONLY the additive constant (`3n + 5`) while preserving the exact same $2$-adic / $3$-adic multiplicative multipliers $3$ and $2$ immediately creates multiple positive cycles (all kernel-verified via `decide`):

| Map | $t_{\min}$ | Shortened Period $S$ | Odd Steps $K$ | Denominator $2^S - 3^K$ | Exact Shortened Periodic Orbit |
|---|---:|---:|---:|---:|---|
| $3n - 1$ | $1$ | $1$ | $1$ | $-1$ | $[1]$ |
| $3n - 1$ | $5$ | $3$ | $2$ | $-1$ | $[5, 7, 10]$ |
| $3n - 1$ | $17$ | $11$ | $7$ | $-139$ | $[17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34]$ |
| $3n + 5$ | $1$ | $3$ | $1$ | $5$ | $[1, 4, 2]$ |
| $3n + 5$ | $5$ | $2$ | $1$ | $1$ | $[5, 10]$ |
| $3n + 5$ | $19$ | $5$ | $3$ | $5$ | $[19, 31, 49, 76, 38]$ |
| $3n + 5$ | $23$ | $5$ | $3$ | $5$ | $[23, 37, 58, 29, 46]$ |

**Proof.** Part (1) rearranges `trajectory_equation` ($2^S T^{(S)}(x) = 3^K x + B_S(x)$) and cancels $2^S > 0$. Part (2) is directly verified in the Lean 4 kernel by `decide`. $\square$

**Barrier takeaway:** For `3n + 5`, the denominator $2^S - 3^K$ is *literally identical* to `3n + 1`, yet non-trivial primitive cycles appear already at $(K, S) = (3, 5)$ ($t_{\min} = 19$ and $t_{\min} = 23$) because multiplying $B_S$ by $5$ makes $5 = 2^5 - 3^3$ divide the numerator! Therefore, **NO proof method that treats $B_S(x)$ only by size bounds, $2$-adic parity equidistribution, or $3$-adic spectral gaps — without capturing the exact divisibility $(2^S - 3^K) \nmid B_S(x)$ sensitive to both `$+$` and `$1$` — can ever rule out arbitrary-$m$ cycles of $3n + 1$.**

---

## 3. The Four-Way Master Collatz Equivalence Theorem

To close the formal architecture across all twelve monographs, we prove in pure Lean 4 that the classical Collatz Conjecture, Terras's stopping-time formulation, the boundedness + no-cycle dynamical formulation, and our Monograph 3 Repunit Hierarchy formulation are **strictly logically equivalent**.

### Theorem 12.3 (Four-Way Master Collatz Equivalence Theorem)

*Lean 4 verification:* [`pigeonhole_nat`](../lean/CollatzResearch/Doc12ArbitraryCyclesAndEquivalences.lean), [`theorem_12_3_master_collatz_equivalences`](../lean/CollatzResearch/Doc12ArbitraryCyclesAndEquivalences.lean)

The following four mathematical statements are mutually equivalent in pure Lean 4:

1. **`FullCollatz`:** Every integer $n \ge 1$ reaches $1$ under $T$: $\forall n \ge 1,\; \exists s,\; T^{(s)}(n) = 1$.
2. **`AllFiniteStoppingTime`:** Every integer $n \ge 2$ drops strictly below itself: $\forall n \ge 2,\; \exists s \ge 1,\; T^{(s)}(n) < n$.
3. **`BoundedAndNoNonTrivialCycles`:** Every orbit of $T$ is bounded ($\forall n \ge 1,\; \exists B,\; \forall s,\; T^{(s)}(n) \le B$), AND no non-trivial periodic point $n \ge 3$ exists ($\forall n \ge 3,\; \forall S \ge 1,\; T^{(S)}(n) \ne n$; note that $1 \leftrightarrow 2$ is the unique trivial cycle of $T$).
4. **`RepunitHierarchyDescent`:** Every odd integer reaches some repunit $2^k - 1$ ($k \ge 1$) under $C = \mathrm{collatzOdd}$, AND every repunit $2^k - 1$ ($k \ge 2$) reaches a strictly smaller repunit $2^j - 1$ ($1 \le j < k$) under $C$.

**Proof.**
- **(1) $\iff$ (2):** Forward is immediate (since $1 < n$ for $n \ge 2$); converse follows by strong induction on $n \ge 1$ using positivity of $T^{(s)}(n)$.
- **(1) $\iff$ (3):** If $n$ reaches $1$ at step $s_0$, all subsequent iterates stay in $\{1, 2\}$, bounding the orbit by $\max(\max_{j \le s_0} T^{(j)}(n), 2)$; any periodic point $n$ with period $S$ satisfies $n = T^{(S s_0)}(n) = T^{(S s_0 - s_0)}(1) \le 2$, excluding $n \ge 3$. Conversely, if $T^{(s)}(n) \le B$ for all $s$, our pure-$\mathbb{N}$ pigeonhole principle (`pigeonhole_nat`) produces $i < j$ with $T^{(i)}(n) = T^{(j)}(n)$, making $y = T^{(i)}(n)$ periodic of period $j - i \ge 1$; absent non-trivial periodic points, $y \in \{1, 2\}$, so $n$ reaches $1$ at step $i$ or $i + 1$.
- **(1) $\iff$ (4):** Forward uses `reach_one_short_implies_odd` (noting $1 = 2^1 - 1$). Conversely, strong induction on $k \ge 1$ sends every repunit $2^k - 1$ to $1$ under $C$; any $n \ge 1$ drops to $\mathrm{oddPart}(n)$ in $\nu_2(n)$ steps of $T$, reaches a repunit, then reaches $1$, and `iter_collatzOdd_as_collatzShort` lifts the $C$-orbit back to $T$. $\square$

---

## 4. Master Synthesis of the 12-Monograph Program & The Exact Open Frontier

Across **12 monographs**, **7,455 lines of pure Lean 4** (zero `sorry`, zero `native_decide`, zero custom axioms, **79 kernel-audited theorems**), and **42 automated Python tests**, this research program has built an end-to-end verified bridge from Samarth Pusalkar's 2020 lattice geometry to the modern frontier of Collatz research:

### What Has Been Rigorously Proved & Kernel-Verified

| Pillar | Key Machine-Verified Achievements (Monographs 01–12) |
|---|---|
| **Lattice Geometry & Binary Algebra (Docs 01–05)** | Exact lattice step/collapse laws $H(x, -y) = 3^x(y+1) - 1$, bitwise carry algebra, Right-$k$ Countdown, Repunit Odd–Even Pairing (Thm 3.6), All-Singleton Preimage Law (Thm 3.7), 2-adic LTE alternation (Thm 3.8), unshifted multi-block decomposition, exact $\omega(3^s)$ countdown popcount (Thm 4.5), window periodicity $2^{l-2}$ & exact $\bmod 8$ density $\frac{1}{2} + \frac{1}{l}$ (Thm 5.3). |
| **Ergodic Theory & $3$-Adic Spectral Gaps (Docs 06 & 10)** | Exact $(2,3)$-adic valuation conservation (Thm 6.1), exact parity bijection $\Phi_N$ (Thm 6.2), pure-$\mathbb{N}$ Terras (1976) & Korec ($\theta = 4/5$) density-one theorems (Thms 6.3–6.5), exact operator-algebraic Tao half-shift duality $\Psi \stackrel{d}{=} 2^{-1}\Gamma$ (Thm 6.6), deterministic $r$-step $3$-adic regeneration & memory erasure (Thm 10.1), pure-$\mathbb{Z}$ Doeblin $\ell^1$ spectral gap $(1 - 2^{-(r-1)})^k$ (Thm 10.2), exact Eisenstein 3-fiber contraction $\mathrm{N}(X^2 + X\omega + \omega^2) = (X-1)^2(X^2+X+1)$ ($1/\sqrt{7}$ at $r=2$) & zero-axiom mod-9 stationary measures (Thm 10.3). |
| **Global & Universal Cycle Exclusions (Docs 07, 09 & 12)** | Exact Dual Lattice $m$-Cycle Equation (Thm 7.1), Baker-free exclusions for multiples of $3$ & repunit $1$-/$2$-cycles (Thm 7.2), Universal Exponential Height Theorem for ALL $m \ge 1$ ($0.03\%$ of optimal, Thm 9.1), Universal Fixed-$m$ Finiteness $K < 2^{3m+45}$ for ALL $m \ge 1$ (Thm 9.2), unconditional $t_{\min} > 6000$ (Thm 9.3), **complete global non-existence of ALL non-trivial $1$-, $2$-, $3$-, $4$-, $5$-, and $6$-cycles** (Thm 9.4, conditioned explicitly on LMN 1995), **unconditional arbitrary-$m$ length bound $K \ge 94, S \ge 149$ ($\ge 243$ steps)** & Eliahou-type **$K \ge 301{,}739, S \ge 478{,}245$ ($\ge 779{,}984$ steps)** under floor $1.085 \times 10^{12}$ (Thm 12.1). |
| **2-Adic Stabilization, Divergent Orbits & Equivalences (Docs 08, 11 & 12)** | Quadratic recurrence $X_{a+1} = X_a + 2^{a+1} X_a^2 \to \frac{u}{4}\log_2 3$ & Mod-16 lock (Thm 8.1), Gersonides (1343) & $\omega(3^s) \ge 3, 4$ bounds (Thm 8.2), Dual $3\Delta - 1$ recurrence & $\Delta_N > 1$ barrier (Thm 8.3), exact Shadow Lattice Phase Duality $\Delta_N > 1 + (2/3)^k(2^\ell - 1)$ & bounded-shadow halving cap (Thm 11.1), exact $> 63\%$ odd-step floor & density-zero divergent orbits (Thm 11.2), **uniform $> 134{,}391\times$ ($\approx 134{,}392\times$) post-peak collapse** for ALL infinitely many $2^{2^a} - 1$ and $2^{2^a - 1} - 1$ ($a \ge 62$, Thm 11.3), and the Four-Way Master Collatz Equivalence (Thm 12.3). |

### The Two Exact Open Barriers of the Full Collatz Conjecture

By Theorem 12.3 (`FullCollatz ↔ BoundedAndNoNonTrivialCycles`), proving the full Collatz Conjecture reduces with mathematical exactness to overcoming **two genuinely open problems in modern mathematics**:

1. **The Arbitrary-$m$ Cycle Divisibility Barrier:** Theorem 9.2(4) proves finiteness for every fixed $m$, Theorem 9.4 eliminates $1 \le m \le 6$ globally, and Theorem 12.1 forces any arbitrary-$m$ cycle to have $\ge 779{,}984$ standard steps (under Barina's floor). Yet as $m \to \infty$, the exponential height lower bound $t_{\min} \gtrsim 2^{K / (\log_2 3)^m}$ collapses to a sub-exponential threshold, leaving the exact divisibility $(2^S - 3^K) \mid B_S(x)$ (Theorem 12.2(1)) unobstructed by current linear forms in logarithms. Moreover, Theorem 12.2(2) proves that any resolution MUST distinguish `$+1$` from `$-1$` and `$+5$`.
2. **The Zero-Density Individual Divergent-Orbit Barrier:** Theorems 6.5 and 11.2 prove that almost all integers contract strictly below $3 n^{4/5}$ (and Tao 2019/2022 improves this to $f(n)$ for any $f(n) \to \infty$ in logarithmic density), while Theorem 11.1 proves that any divergent orbit with bounded shadow residual must suffer permanently capped halvings ($2^\ell < B$). However, bridging from density-$1$ / ergodic equidistribution to **every single individual positive integer** (ruling out a measure-zero exceptional orbit maintaining $> 63.09\%$ odd steps forever, or controlling repunit trajectories $2^{2^a} - 1$ beyond their $a + 1$ $2$-adic stabilization horizon) requires new global Diophantine or arithmetic-dynamical rigidity tools beyond currently known mathematics.

Everything proved in this repository stands as permanent, machine-checked mathematics — zero gaps, zero hidden axioms, and total honesty about where verified truth ends and the open frontier begins.

> **Subsequent Frontier Advances (Monographs 13–20):** Every quantitative threshold summarized at the Monograph 12 milestone above has been substantially sharpened in [Monographs 13–20](20-matrix-lattice-modular-and-abc-barriers.md) (expanding to **155 kernel-audited Lean 4 theorems** across **18,242 lines**): global fixed-$m$ exclusion jumps from $1 \le m \le 6$ to $1 \le m \le 77 / 82$ in Monograph 13 and then via exact $s$-arc shell partitions to **$1 \le m \le 88$** under $2^{68}$ and **WORLD RECORD MATCH $1 \le m \le 91$** under $2^{71}$ in [Monograph 19](19-world-record-m91-and-arc-partitions.md); infinite unbounded-$m$ families (ALL balanced/Christoffel words, pure $m = K$, ALL Stern–Brocot 2-block words $u^a v^b$, and renormalized $r$-block cycles up to **$r \le 4{,}000$**) are eliminated in [Monographs 17–18](18-stern-brocot-renormalization.md); arbitrary-$m$ cycle length jumps from $779{,}984$ to **Hercher's (2023) exact `186,265,759,595` standard steps** under $2^{68}$; Korec density-one sharpens from $0.80$ to **$\theta = 0.793$** with formal multi-stage `PushforwardSkewBound` Tao bridge; $\omega(3^s)$ is completely classified for $\le 3$ (**$\omega(3^s) \ge 4$ for ALL $s \ge 5$**); divergent odd-step density sharpens to **$> 63.09\%$**; universal repunit post-peak collapse jumps to **$> 5.70 \times 10^{24}\times$** ($N = 255$); and arbitrary-$m$ cycle denominators obey the **Mod-24 / Mod-5 / Mod-7 locks** and a **21.69-billion-decimal-digit lower bound** ($2^{72{,}057{,}431{,}991} < D$).

Reproducible via `PYTHONPATH=src python3 -m collatz_research.cli arbitrary-cycles` or `experiments/frontier_study.py arbitrary`.
