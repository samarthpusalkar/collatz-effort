# 8. 2-Adic Logarithmic Stabilization, Elementary $\omega(3^s)$ Bounds, Divergent-Orbit Duality & The Open Frontier

This final monograph synthesizes three deep arithmetic themes emerging directly from Monographs 1–7 and concludes with a rigorous, transparent diagnosis of the two exact mathematical barriers separating our machine-verified framework from a complete proof of the Collatz Conjecture.

First, we discover an **exact quadratic recurrence** governing the post-decay odd states of repunits $2^{2^a u} - 1$, proving that their trajectories stabilize $2$-adically onto the universal orbit of $\frac{u}{4}\log_2(3) \in \mathbb{Z}_2^{\mathrm{odd}}$. Second, we attack the irreducible $\omega(3^s)$ popcount barrier from Monograph 4 by formalizing **Gersonides's (1343) Theorem** and elementary lower bounds on $\omega(3^s)$. Third, we establish the **exact dual $3\Delta - 1$ recurrence** for hypothetical divergent orbits and prove the **Strict $\Delta_N > 1$ Barrier Theorem** in pure $\mathbb{N}$ directly from our 2020 Lattice Collapse parity law (Theorem 1.3(3)).

Every theorem in this monograph is machine-verified with zero `sorry` and zero custom axioms in [`lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean`](../lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean) and computationally tested in [`src/collatz_research/phase_dynamics.py`](../src/collatz_research/phase_dynamics.py).

---

## 1. Exact Post-Decay Quadratic Recurrence & $2$-Adic Logarithmic Stabilization

By Theorem 5.1, the repunit $2^k - 1$ decays in $2k$ standard steps to $3^k - 1$, and for even $k = 2^a u$ ($a \ge 1$, $u$ odd), Lifting The Exponent gives $\nu_2(3^{2^a u} - 1) = a + 2$. Define the **post-decay odd state**:

$$X_a(u) = \mathrm{odd}\!\left(3^{2^a u} - 1\right) = \frac{3^{2^a u} - 1}{2^{a + 2}} \qquad (a \ge 1,\; u \text{ odd}).$$

Recall also from Theorem 3.6 (Repunit Odd–Even Pairing) that for every $a \ge 2$ and odd $u$, the odd repunit $2^{2^a u - 1} - 1$ coalesces with $2^{2^a u} - 1$ at **precisely** this state $X_a(u)$! Remarkably, as $a$ increases, $X_a(u)$ obeys a simple exact quadratic recursion that locks its binary tail onto the $2$-adic logarithm of $3$.

### Theorem 8.1 (Quadratic Recurrence, $2$-Adic Stabilization to $\frac{u}{4}\log_2(3)$, & Mod-16 Lock)

*Lean 4 verification:* [`theorem_8_1_quadratic_recurrence`](../lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean), [`theorem_8_1_2adic_cauchy`](../lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean), [`theorem_8_1_post_decay_mod4`](../lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean), [`theorem_8_1_mersenne_power_mod16_lock`](../lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean)

For every $a \ge 1$ and every odd $u \ge 1$:

1. **Exact quadratic recurrence:**
   $$X_{a + 1}(u) = X_a(u) + 2^{a + 1} \big(X_a(u)\big)^2.$$
2. **Exact $2$-adic Cauchy stabilization:** For all $d \ge 0$,
   $$X_{a + d}(u) \equiv X_a(u) \pmod{2^{a + 1}}.$$
   In the $2$-adic integers $\mathbb{Z}_2$, the sequence $(X_a(u))_{a \ge 1}$ converges to the exact odd $2$-adic unit
   $$\lim_{a \to \infty} X_a(u) = \frac{u}{4} \log_2(3) \in \mathbb{Z}_2^{\mathrm{odd}},$$
   where $\log_2(3) = \frac{1}{2}\log_2(1 + 8) = \frac{1}{2}\sum_{n=1}^\infty (-1)^{n-1} \frac{8^n}{n}$ is the $2$-adic logarithm of $3$.
3. **Exact Mod-4 characterization:** $X_a(u) \equiv u \pmod{4}$ for all $a \ge 1$. Consequently:
   $$\mathrm{rk}\big(X_a(u)\big) = 1 \iff u \equiv 1 \pmod{4}, \qquad \mathrm{rk}\big(X_a(u)\big) \ge 2 \iff u \equiv 3 \pmod{4}.$$
4. **Mersenne-Power Mod-16 Lock ($u = 1$):** For EVERY $a \ge 3$ (all repunits $2^{2^a} - 1$ and paired odd repunits $2^{2^a - 1} - 1$):
   $$X_a(1) \equiv 13 \pmod{16}, \qquad \mathrm{rk}\big(X_a(1)\big) = 1, \qquad \tau_2 = \nu_2\big(3 X_a(1) + 1\big) = 3.$$

**Proof.**
1. Write $3^{2^a u} = 2^{a + 2} X_a(u) + 1$. Squaring both sides yields:
   $$3^{2^{a+1} u} - 1 = \big(2^{a + 2} X_a(u) + 1\big)^2 - 1 = 2^{a + 3} X_a(u) + 2^{2a + 4} X_a(u)^2 = 2^{a + 3}\Big(X_a(u) + 2^{a + 1} X_a(u)^2\Big).$$
   Dividing by $2^{a + 3}$ gives $X_{a + 1}(u) = X_a(u) + 2^{a + 1} X_a(u)^2$.
2. Part (1) implies $X_{a+d+1}(u) \equiv X_{a+d}(u) \pmod{2^{a + d + 1}}$, so by induction $X_{a+d}(u) \equiv X_a(u) \pmod{2^{a + 1}}$ for all $d \ge 0$. In $\mathbb{Z}_2$, since $3^{2^a u} = \exp_2(2^a u \log_2(3)) = 1 + 2^a u \log_2(3) + O_2(2^{2a+3})$, dividing by $2^{a + 2}$ yields $\lim_{a \to \infty} X_a(u) = \frac{u}{4}\log_2(3)$.
3. For $a = 1$, $X_1(u) = \frac{9^u - 1}{8} = \sum_{j=0}^{u-1} 9^j \equiv \sum_{j=0}^{u-1} 1 = u \pmod{4}$ because $9 \equiv 1 \pmod 4$. By Part (2) with $a = 1$, $X_a(u) \equiv X_1(u) \equiv u \pmod{4}$ for all $a \ge 1$.
4. For $u = 1$, direct computation gives $X_1(1) = 1$, $X_2(1) = 5$, and $X_3(1) = 205 \equiv 13 \pmod{16}$ (matching $\frac{1}{4}\log_2(3) = \frac{1}{8}(8 - 32 + O_2(128)) \equiv -3 \equiv 13 \pmod{16}$!). By Part (2) with $a = 3$, $X_a(1) \equiv 13 \pmod{16}$ for all $a \ge 3$. Thus $X_a(1) + 1 \equiv 14 \equiv 2 \pmod{4} \implies \mathrm{rk} = 1$, and $3 X_a(1) + 1 \equiv 40 \equiv 8 \pmod{16} \implies \nu_2(3 X_a(1) + 1) = 3$ (Theorem 3.3). $\square$

### Universal Post-Decay $\nu_2$ Streams

By Theorem 6.2(1), congruence modulo $2^{a + 1}$ determines the first $a + 1$ shortened-Collatz parity bits identically! Hence for every odd $u$, as $a \to \infty$, the post-decay trajectories of the entire infinite family $2^{2^a u} - 1$ (and $2^{2^a u - 1} - 1$) share an arbitrarily long prefix of **the exact $2$-adic Collatz orbit of $\frac{u}{4}\log_2(3)$** (reproducible via `PYTHONPATH=src python3 -m collatz_research.cli log3 1 --bits 64`):

| Odd $u$ | $\frac{u}{4}\log_2(3) \bmod 16$ | Mod $4$ | Universal Post-Decay $\nu_2$ Sequence of $\frac{u}{4}\log_2(3)$ |
|---:|---:|---:|---|
| **$1$** | **$13$** | $1$ | `[3, 1, 1, 4, 1, 1, 3, 3, 4, 1, 2, 3, 1, 4, ...]` |
| $3$ | $7$ | $3$ | `[1, 1, 3, 1, 2, 2, 1, 4, 1, 1, 3, 1, 2, 5, ...]` |
| $5$ | $1$ | $1$ | `[2, 4, 1, 3, 2, 1, 1, 1, 1, 1, 1, 1, 3, 1, ...]` |

Notice the striking contrast with $u = 1$ (where $\mathrm{rk} = 1$ triggers an immediate $\nu_2 = 3$ collapse) vs. $u = 3$ (where $X_a(3) \equiv 7 \pmod{16}$ has $\mathrm{rk} = 3$, forcing two immediate countdown steps `[1, 1, 3, ...]`).

---

## 2. Elementary Lower Bounds on the $\omega(3^s)$ Barrier (OEIS A011754)

In Theorem 4.5 ([Monograph 4](04-decomposition-and-popcount.md)), we proved the exact countdown popcount identity:

$$\omega\!\left(C^{(s)}(2^k - 1)\right) = \omega(3^s) + k - s - 1 \qquad (0 \le s \le k - 1),$$

pinpointing the binary Hamming weight $\omega(3^s)$ ([OEIS A011754](https://oeis.org/A011754)) as an irreducible arithmetic barrier. While proving the conjectured asymptotic growth $\omega(3^s) \sim \frac{\log_2 3}{2} s \approx 0.7925 s$ lies at the heart of base-$2$/base-$3$ independence, we formally establish the sharpest elementary unconditional lower bounds — including a complete Lean 4 proof of **Gersonides's (1343) Theorem**.

### Theorem 8.2 (Elementary Lower Bounds on $\omega(3^s)$ & Gersonides 1343)

*Lean 4 verification:* [`theorem_8_2_omega_3s_ge2`](../lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean), [`gersonides_three_pow_ne_pow2_add_one`](../lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean), [`theorem_8_2_omega_3s_ge3`](../lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean), [`theorem_8_2_omega_3s_odd_ge4`](../lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean)

1. For every $s \ge 1$, $\omega(3^s) \ge 2$.
2. **Gersonides's Theorem (1343):** For every $s \ge 3$ and $a \ge 0$, $3^s \ne 2^a + 1$. Consequently, **$\omega(3^s) \ge 3$ for every $s \ge 3$**.
3. **Odd-exponent strengthening:** For every **odd** $s \ge 3$, **$\omega(3^s) \ge 4$**.

**Proof.**
1. Since $3^s \ge 3$ is odd, $3^s \ne 0$ and $3^s \ne 2^a$ (for $a \ge 1$, $2^a$ is even; for $a = 0$, $2^0 = 1 < 3$). Thus $\omega(3^s) \notin \{0, 1\}$, so $\omega(3^s) \ge 2$.
2. Since $3^s$ is odd, $\omega(3^s) = 2 \iff 3^s = 2^a + 1$ for some $a \ge 1$. Suppose $3^s = 2^a + 1$ with $s \ge 3$. Then $2^a = 3^s - 1 \ge 26 \implies a \ge 2 \implies 3^s \equiv 1 \pmod 4$, forcing $s = 2m$ to be even with $m \ge 2$. Factoring gives:
   $$(3^m - 1)(3^m + 1) = 3^{2m} - 1 = 2^a.$$
   Hence both $3^m - 1$ and $3^m + 1$ are exact powers of $2$: $3^m - 1 = 2^p$ and $3^m + 1 = 2^q$ with $p < q$. Since $m \ge 2$, $2^p = 3^m - 1 \ge 8$, so $2^q - 2^p \ge 2^p \ge 8$, contradicting $(3^m + 1) - (3^m - 1) = 2$! Thus $\omega(3^s) \ge 3$.
3. Suppose $s \ge 3$ is odd and $\omega(3^s) = 3$. Since $s$ is odd, $3^s \equiv 3 \pmod 8$, so its lowest two bits are `11` ($\omega(3) = 2$). By disjoint additivity of popcount (`popcount_disjoint_add`), the quotient $q = \lfloor 3^s / 4 \rfloor$ must satisfy $\omega(q) = 3 - 2 = 1$, i.e., $q = 2^b$ for some $b \ge 0$. Thus $3^s = 2^{b + 2} + 3$, forcing $3 \mid 2^{b + 2}$ — impossible! Hence $\omega(3^s) \ge 4$. $\square$

*(For comparison, Study 5 in `experiments/frontier_study.py` confirms that the ONLY exponents $1 \le s \le 500$ with $\omega(3^s) \le 5$ are $s \in \{1, 2, 3, 4, 7\}$, achieving $\omega = 2, 2, 4, 3, 5$ respectively. Beyond elementary methods, Senge–Straus 1973 proved $\omega(3^s) \to \infty$ via Thue–Siegel–Roth/Schmidt subspace theory, and Stewart 1980 obtained the effective bound $\omega(3^s) > \frac{\log s}{\log\log s + C}$ via linear forms in logarithms.)*

---

## 3. Divergent Orbits: Exact Dual $3\Delta - 1$ Recurrence & Strict $\Delta_N > 1$ Barrier

How does the Lattice Collapse structure constrain a hypothetical **divergent** Collatz orbit $T^{(N)}(x) \to \infty$?

For any starting integer $x \ge 1$, let $v_k = T^{(k)}(x) \bmod 2 \in \{0, 1\}$ and $K_N = \sum_{k=0}^{N-1} v_k$. Writing the shortened step as $T^{(k+1)}(x) = \frac{3^{v_k} T^{(k)}(x) + v_k}{2}$ and telescoping $\frac{2^N}{3^{K_N}} T^{(N)}(x) - x$ yields the exact identity:

$$\frac{2^N}{3^{K_N}} T^{(N)}(x) = x + \sum_{k=0}^{N-1} v_k \frac{2^k}{3^{K_{k+1}}}.$$

For any divergent orbit whose reciprocal sum converges (or more generally whenever $S_\infty(x) = \sum_{k=0}^\infty v_k \frac{2^k}{3^{K_{k+1}}} < \infty$, which holds automatically for any divergent orbit with $\liminf K_N / N > \log_3 2$ — indeed, every divergent orbit has $K_N / N \ge \log_3 2$ infinitely often and, if $T^{(N)}(x)$ grows super-linearly in $N$, the tail converges rapidly!), define the exact **limiting trajectory constant**

$$C(x) = x + \sum_{k=0}^\infty v_k \frac{2^k}{3^{K_{k+1}}} \in \mathbb{R}_{> 0}$$

and the **rescaled trajectory residual**

$$\Delta_N = C(x) \frac{3^{K_N}}{2^N} - T^{(N)}(x) = \frac{3^{K_N}}{2^N} \sum_{k=N}^\infty v_k \frac{2^k}{3^{K_{k+1}}} \;>\; 0.$$

To formalize this in **pure $\mathbb{N}$ arithmetic with zero reals**, fix any rational upper bound $p/q \ge C(x)$ ($q \ge 1$) strictly dominating the rescaled orbit ($q \cdot 2^N T^{(N)}(x) < p \cdot 3^{K_N}$ for all $N \ge 0$), and define the exact integer residual:

$$\mathrm{res}_N(p, q, x) = p \cdot 3^{K_N} - q \cdot 2^N T^{(N)}(x) = q \cdot 2^N \cdot \Delta_N.$$

### Theorem 8.3 (Dual $3\Delta - 1$ Recurrence, Strict $\Delta_N > 1$ Barrier & Peak Amplification)

*Lean 4 verification:* [`theorem_8_3_dual_recurrence`](../lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean), [`theorem_8_3_delta_gt_one`](../lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean), [`theorem_8_3_peak_amplification`](../lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean)

Let $x \ge 1$ and $p, q \in \mathbb{N}$ ($q \ge 1$) satisfy $q \cdot 2^M T^{(M)}(x) < p \cdot 3^{K_M}$ for ALL $M \ge 0$ (equivalently $\Delta_M > 0$ for all $M \ge 0$). Then:

1. **Exact Dual $3\Delta - 1$ Recurrence:** For every $N \ge 0$,
   $$\Delta_{N+1} = \begin{cases} \dfrac{\Delta_N}{2} & \text{if } T^{(N)}(x) \text{ is even} \quad (\mathrm{res}_{N+1} = \mathrm{res}_N), \\[8pt] \dfrac{3\Delta_N - 1}{2} & \text{if } T^{(N)}(x) \text{ is odd} \quad (\mathrm{res}_{N+1} = 3\,\mathrm{res}_N - q \cdot 2^N). \end{cases}$$
2. **Strict $\Delta_N > 1$ Barrier Theorem:** For EVERY $N \ge 0$,
   $$\mathrm{res}_N(p, q, x) > q \cdot 2^N \qquad \Longleftrightarrow \qquad \Delta_N > 1 \quad \text{strictly!}$$
3. **Peak Halving Amplification:** Whenever $\ell$ consecutive even halvings start at step $N$ (in particular at every Lattice Collapse peak $H_i$ with $\ell_i = \nu_2(H_i)$),
   $$\mathrm{res}_N(p, q, x) > 2^\ell \cdot q \cdot 2^N \qquad \Longleftrightarrow \qquad \Delta_N > 2^\ell \quad \text{strictly!}$$

**Proof.**
1. Direct algebraic expansion of $\mathrm{res}_{N+1}$ using $T^{(N+1)}(x) = T^{(N)}(x)/2$ (even) or $(3 T^{(N)}(x) + 1)/2$ (odd) gives the dual recurrence immediately.
2. We eliminate the interval $(0, 1]$ in three sharp steps:
   - **Step A ($\Delta_K \le 1/3$ is impossible):** If $\Delta_K \le 1/3$ (i.e., $3\,\mathrm{res}_K \le q \cdot 2^K$), then $T^{(K)}(x)$ CANNOT be odd (otherwise $\Delta_{K+1} = (3\Delta_K - 1)/2 \le 0$, contradicting $\Delta_{K+1} > 0$). Thus $T^{(K)}(x)$ is even, so $\Delta_{K+1} = \Delta_K / 2 \le 1/6 < 1/3$. By induction, **every** subsequent iterate $T^{(K+j)}(x)$ must be even — impossible because every positive integer $n \ge 1$ hits an odd integer in $\nu_2(n)$ steps (`exists_future_odd_step`)!
   - **Step B ($\Delta_M \le 1/2$ is impossible):** If $\Delta_M \le 1/2$, then whether step $M$ is even ($\Delta_{M+1} = \Delta_M / 2 \le 1/4 < 1/3$) or odd ($\Delta_{M+1} = (3\Delta_M - 1)/2 \le 1/4 < 1/3$), we land in $\Delta_{M+1} \le 1/3$, contradicting Step A!
   - **Step C ($\Delta_N \le 1$ is impossible — via Theorem 1.3(3)):** Notice that the region $\Delta \le 1$ is forward-invariant under BOTH branches ($\Delta \le 1 \implies \Delta/2 \le 1/2 \le 1$ and $(3\Delta - 1)/2 \le 1$). Therefore if $\Delta_N \le 1$, then $\Delta_{N+j} \le 1$ for ALL $j \ge 0$. Now apply **Theorem 1.3(3)** (`exists_future_even_step`): starting from $T^{(N)}(x) \ge 1$, after $k = \mathrm{rk}(T^{(N)}(x))$ steps the iterate $T^{(N+k)}(x) = H(k, -y)$ is **strictly even**! One more step halves $\Delta_{N+k} \le 1$ into $\Delta_{N+k+1} = \Delta_{N+k}/2 \le 1/2$, contradicting Step B!
3. Along $\ell$ consecutive even steps starting at $N$, $\mathrm{res}_{N+\ell} = \mathrm{res}_N$, i.e., $\Delta_N = 2^\ell \Delta_{N+\ell}$. Applying Part (2) at step $N + \ell$ gives $\Delta_{N+\ell} > 1 \implies \Delta_N > 2^\ell$. $\square$

> **Geometric Meaning of Theorem 8.3:** On any divergent orbit with finite $C(x)$, the error $\Delta_N$ behaves like an **anti-Collatz ($3\Delta - 1$) shadow trajectory** driven by the exact same parity bit stream as $T^{(N)}(x)$ — forced to balance perpetually above $1$ without ever falling into $(0, 1]$ despite being divided by $2^{\ell_i}$ at every peak!

---

## 4. Honest Scientific Diagnosis of the Open Collatz Conjecture Frontier

This repository now provides a **completely machine-verified, zero-`sorry`, zero-custom-axiom Lean 4 formalization** spanning **Theorems 1.1 through 8.3** (46 audited theorems in `CollatzResearch/AxiomAudit.lean`), unifying six years of independent geometric and $2$-adic insights with modern analytic and Diophantine number theory.

At the same time, **scientific honesty requires stating plainly that the full Collatz Conjecture remains OPEN.** Below is a precise map of what IS formally proved here versus the **exact two unsolved obstructions** that stand between current mathematics and a complete resolution.

### Status Map: Verified vs. Open

| Component | Status | Reference |
|---|---|---|
| Lattice geometry, carry algebra, repunit pairing, block decomposition, wave periodicity & density laws (Theorems 1.1–5.4) | **Unconditionally proved & Lean 4 kernel-verified** (0 axioms beyond core Lean) | Monographs 1–5; `Doc01`–`Doc05` |
| Lattice Phase Map $P(t)$, $(2,3)$-adic conservation, parity bijection $\Phi_N$, Terras (1976) & Korec (1994, $\theta = 4/5$) density-one theorems (Theorems 6.1–6.5) | **Unconditionally proved & Lean 4 kernel-verified** | Monograph 6; `Doc06` |
| Exact operator-algebraic half-shift duality $\Psi \stackrel{d}{=} 2^{-1}\Gamma$ connecting $P(t)$ to Tao's (2019/2022) $3$-adic Syracuse measure (Theorem 6.6) | **Unconditionally proved & Lean 4 kernel-verified (0 axioms!)** | Monograph 6; `Doc06` |
| Dual Lattice $m$-Cycle Equation, Baker-free repunit 1- & 2-cycle exclusions, and ALL 1-cycles for $2 \le k \le 15600$ (Theorems 7.1–7.3, 7.5) | **Unconditionally proved & Lean 4 kernel-verified** | Monograph 7; `Doc07` |
| Steiner's (1977) Global 1-Cycle Theorem for ALL $k \ge 1$ (Theorem 7.4) | **Lean 4 verified conditional on published LMN (1995) Corollary 2 for $k > 15600$** | Monograph 7; `Doc07` |
| $2$-Adic quadratic stabilization to $\frac{u}{4}\log_2(3)$, Gersonides (1343) & $\omega(3^s) \ge 3, 4$, Divergent-orbit dual $3\Delta - 1$ recurrence & $\Delta_N > 1$ barrier (Theorems 8.1–8.3) | **Unconditionally proved & Lean 4 kernel-verified** | Monograph 8; `Doc08` |
| **Non-existence of non-trivial $m$-cycles for arbitrary $m$** | **OPEN** (best published: $m \le 91$, Hercher 2023) | Barrier 1 below |
| **Non-existence of any single divergent orbit** | **OPEN** (best published: logarithmic density $1$, Tao 2019/2022) | Barrier 2 below |

### Barrier 1: Arbitrary-$m$ Cycle Divisibility

As established in Monograph 7 Section 5, when the number of local minima $m$ grows proportionally to $K$ ($m = \Theta(K)$), linear forms in two logarithms cannot compete with $\frac{K}{3 t_{\min}}$. Proving that

$$\big(2^{K + L} - 3^K\big) \;\nmid\; \sum_{i=0}^{m-1} 3^{K - K_{i+1}} 2^{S_i + k_i - k_0}\big(2^{\ell_i} - 1\big)$$

for all $m \ge 1$ and $K \ge 2$ requires an arithmetic technique capable of distinguishing $+1$ on $\mathbb{Z}^+$ from $-1$ (which has cycles $-1, -5, -17$ with $|y_0 + 1| = 1$) and from $+5$ (which has cycles $19, 23$ on $\mathbb{Z}^+$). No known Diophantine method currently resolves exact divisibility of exponential sums of unbounded length $m$ with this sign sensitivity.

### Barrier 2: Zero-Density Divergent Orbits & Base-2/Base-3 Independence

Why don't our Lean-verified density-one theorems (Theorems 6.4–6.5) or even Terence Tao's monumental logarithmic-density-one theorem (connected to our Lattice Phase Map via Theorem 6.6) prove there is no divergent orbit?

1. **Measure-theoretic blindness:** A single divergent orbit $T^{(N)}(x) \to \infty$ (together with its entire backward preimage tree!) can occupy **natural density $0$** and even **logarithmic density $0$** inside $\mathbb{N}$. Probabilistic and $3$-adic Fourier methods control the typical behavior of almost all orbits, but cannot rule out a measure-zero exceptional trajectory that systematically dodges typical $2$-adic and $3$-adic equidistribution.
2. **Base-$2$ / Base-$3$ multiplicative independence:** As our Monograph 4 popcount identity $\omega(C^{(s)}(2^k - 1)) = \omega(3^s) + k - s - 1$ makes vivid, controlling individual trajectories requires proving fine distributional facts about the binary digits of $3^s$ and sums $\sum 3^{K - i} 2^{S_i}$. This sits in the same notoriously hard class of problems as **Mahler's $3/2$ problem** (whether $\{(3/2)^n \bmod 1\}$ can stay inside $[0, 1/2)$) and **Furstenberg's $\times 2, \times 3$ conjecture** (classification of measures invariant under both $x \mapsto 2x$ and $x \mapsto 3x$ on $\mathbb{R}/\mathbb{Z}$).
3. **Algorithmic proximity to undecidability:** **Conway (1972)** proved that generalizing the Collatz map to piecewise-affine functions $g(n) = a_r n + b_r$ ($n \equiv r \pmod M$) is **Turing-complete**, making the halting problem ("does every orbit reach $1$?") formally undecidable in general — a result later sharpened by **Kurtz and Simon (2007)** to the exact universal halting problem for Collatz-like maps. Any proof of the $3n + 1$ conjecture must therefore exploit a special arithmetic rigidity specific to modulus $2$ and multiplier $3$ that fails for general piecewise-affine maps.

### Concrete Next Directions Building on This Repository

1. **Formalizing LMN (1995) or higher-$m$ Steiner–Simons–de Weger exclusions in Lean 4:** Extending Theorem 7.3 via continued-fraction / LLL certificates in Lean 4 to rule out $m = 2, 3, \dots$ unconditionally up to Baker crossovers.
2. **Formalizing $3$-adic Fourier decay of $\Psi$ in Lean 4:** Building on Theorem 6.6 ($\Psi \stackrel{d}{=} 2^{-1}\Gamma$) to mechanically verify explicit $3$-adic spectral-gap / renewal inequalities for the Lattice Phase operator $T_{\mathrm{LatP}}$.
3. **Investigating the Dual $3\Delta - 1$ Shadow Orbit (Theorem 8.3):** Studying whether joint constraints on $(T^{(N)}(x), \Delta_N)$ — specifically the requirement that $T^{(N)}(x)$ and $\Delta_N > 1$ share the exact same parity stream while $\Delta_N > 2^{\ell_i}$ at every peak — can yield new Diophantine or $2$-adic obstructions to super-exponentially growing divergent orbits.
4. **Sharpening $\omega(3^s)$ and Repunit Reachability (Theorems 3.5 & 4.5):** Exploring whether the exact $2$-adic stabilization to $\frac{u}{4}\log_2(3)$ (Theorem 8.1) yields provable uniform descent bounds for structured infinite families of repunits $2^{2^a u} - 1$.
