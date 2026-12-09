# 8. 2-Adic Logarithmic Stabilization, Elementary $\omega(3^s)$ Bounds, Divergent-Orbit Duality & The Open Frontier

This milestone monograph synthesizes three deep arithmetic themes emerging directly from Monographs 1–7 and maps the frontier research agenda subsequently proved and extended in [Monographs 9–16](16-cycle-denominator-arithmetic-mod24-and-21billion-digits.md).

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

*(Subsequent strengthening: [Monograph 15](15-omega-four-divergent-density-and-ultra-deep-repunits.md) (Theorem 15.1) extends Theorem 8.2 via an elementary 6-line LTE + mod-$3$ + difference-of-squares proof showing **$\omega(3^s) \ge 4$ for ALL $s \ge 5$**, completely classifying $\omega(3^s) \le 3 \iff s \in \{0, 1, 2, 4\}$ with zero axioms! Beyond elementary methods, Senge–Straus 1973 proved $\omega(3^s) \to \infty$ via Thue–Siegel–Roth/Schmidt subspace theory, and Stewart 1980 obtained the effective bound $\omega(3^s) > \frac{\log s}{\log\log s + C}$ via linear forms in logarithms.)*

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

## 4. Honest Scientific Diagnosis & Subsequent Resolution of the Frontier Agenda (Monographs 9–20)

As of Monograph 8, this repository had established Theorems 1.1–8.3 in Lean 4; the subsequent waves ([Monographs 9–20](20-matrix-lattice-modular-and-abc-barriers.md)) have **formally proved and Lean 4 kernel-verified ALL FOUR concrete frontier directions originally posed here** AND eliminated vast infinite families of **unbounded-$m$** cycles while **matching Hercher's (2023) published world record $1 \le m \le 91$** directly inside Lean 4's kernel, expanding the library to **155 kernel-audited theorems across 18,242 lines of pure Lean 4** (zero `sorry`, zero `native_decide`, zero custom axioms).

At the same time, **scientific honesty requires stating plainly that the full Collatz Conjecture remains OPEN.** Below is the updated map of what is now formally proved versus the exact two remaining unsolved obstructions.

### Updated Status Map: Verified vs. Open (Covering Monographs 1–20)

| Component | Status | Reference |
|---|---|---|
| Lattice geometry, carry algebra, repunit pairing, block decomposition, wave periodicity & density laws (Theorems 1.1–5.4) | **Unconditionally proved & Lean 4 kernel-verified** | Monographs 1–5; `Doc01`–`Doc05` |
| Lattice Phase Map $P(t)$, $(2,3)$-adic conservation, parity bijection $\Phi_N$, Terras (1976), Korec ($\theta = 4/5$ & **$\theta = 0.793$**) & Tao half-shift duality $\Psi \stackrel{d}{=} 2^{-1}\Gamma$ | **Unconditionally proved & Lean 4 kernel-verified** | Monographs 6, 14; `Doc06`, `Doc14` |
| $3$-Adic regeneration/memory erasure, Doeblin $\ell^1$ spectral gap $(1 - 2^{-(r-1)})^k$, Eisenstein 3-fiber contraction ($1/\sqrt{7}$ at $r=2$), all-orders fiber vanishing & renewal unrolling | **Unconditionally proved & Lean 4 kernel-verified** | Monographs 10, 14; `Doc10`, `Doc14` |
| Dual Lattice $m$-Cycle Equation, Baker-free repunit exclusions, Universal Height Theorem, unconditional $t_{\min} > 6000$, $K \ge 301{,}739$ ($m \le 6$), arbitrary-$m$ $K \ge 94, S \ge 149$, Gersonides twin, Mod-24 / Mod-5 / Mod-7 locks, **unconditional unbounded-$m$ exclusion of ALL balanced/Christoffel, pure $m = K$, and same-sign Stern–Brocot $u^a v^b$ cycles**, & **Universal 2-Fold Dynamic Range** $2K t_{\min} < (K + 1) x_{\max}$ | **Unconditionally proved & Lean 4 kernel-verified** | Monographs 7, 9, 12, 16, 17, 18, 20; `Doc07`–`Doc20` |
| **Global $m$-cycle & Stern–Brocot exclusions:** $1 \le m \le 6$ (unconditional floor), **$1 \le m \le 88$** ($2^{68}$), **WORLD RECORD MATCH $1 \le m \le 91$** ($2^{71}$); **ALL straddling Stern–Brocot 2-block $u^a v^b$ (LMN alone!)**; **renormalized $r$-block up to $r \le 4{,}000$**; **Hercher (2023) arbitrary-$m$ record $K + S \ge 186{,}265{,}759{,}595$** & **$21.69$-billion-digit denominator** | **Lean 4 verified under explicit published hypotheses** (`LMN1995_GeneralBound` / Barina $2^{68}, 2^{71}$) | Monographs 7, 9, 13, 16, 18, 19; `Doc07`–`Doc19` |
| $2$-Adic stabilization to $\frac{u}{4}\log_2(3)$, **exact classification $\omega(3^s) \le 3 \iff s \in \{0,1,2,4\}$ ($\omega(3^s) \ge 4$ for $s \ge 5$)**, Shadow Phase Duality, **$> 63.09\%$ divergent floor**, Dual-Shadow Dichotomy & **$> 5.70 \times 10^{24}\times$ repunit collapse** | **Unconditionally proved & Lean 4 kernel-verified** | Monographs 8, 11, 15; `Doc08`, `Doc11`, `Doc15` |
| **Non-existence of unstructured non-trivial $m$-cycles for arbitrary unbounded $m \ge 92$** | **OPEN** (best published & formal Lean 4 here: **$m \le 91$** under $2^{71}$, exact $m = 92$ polytope ceiling & squarefree ABC non-obstruction proved in Docs 19–20!) | Barrier 1 below & [Monographs 17–20](20-matrix-lattice-modular-and-abc-barriers.md) |
| **Non-existence of any single divergent orbit** | **OPEN** (best published: logarithmic density $1$, Tao 2019/2022; formal Lean 4 bridge in Monograph 14) | Barrier 2 below & [Monograph 20](20-matrix-lattice-modular-and-abc-barriers.md) |

### Barrier 1: Arbitrary-$m$ Cycle Divisibility

As established in Monograph 7 Section 5, when the number of local minima $m$ grows proportionally to $K$ ($m = \Theta(K)$), linear forms in two logarithms cannot compete with $\frac{K}{3 t_{\min}}$. Proving that

$$\big(2^{K + L} - 3^K\big) \;\nmid\; \sum_{i=0}^{m-1} 3^{K - K_{i+1}} 2^{S_i + k_i - k_0}\big(2^{\ell_i} - 1\big)$$

for all $m \ge 1$ and $K \ge 2$ requires an arithmetic technique capable of distinguishing $+1$ on $\mathbb{Z}^+$ from $-1$ (which has cycles $-1, -5, -17$ with $|y_0 + 1| = 1$) and from $+5$ (which has cycles $19, 23$ on $\mathbb{Z}^+$). No known Diophantine method currently resolves exact divisibility of exponential sums of unbounded length $m$ with this sign sensitivity.

### Barrier 2: Zero-Density Divergent Orbits & Base-2/Base-3 Independence

Why don't our Lean-verified density-one theorems (Theorems 6.4–6.5) or even Terence Tao's monumental logarithmic-density-one theorem (connected to our Lattice Phase Map via Theorem 6.6) prove there is no divergent orbit?

1. **Measure-theoretic blindness:** A single divergent orbit $T^{(N)}(x) \to \infty$ (together with its entire backward preimage tree!) can occupy **natural density $0$** and even **logarithmic density $0$** inside $\mathbb{N}$. Probabilistic and $3$-adic Fourier methods control the typical behavior of almost all orbits, but cannot rule out a measure-zero exceptional trajectory that systematically dodges typical $2$-adic and $3$-adic equidistribution.
2. **Base-$2$ / Base-$3$ multiplicative independence:** As our Monograph 4 popcount identity $\omega(C^{(s)}(2^k - 1)) = \omega(3^s) + k - s - 1$ makes vivid, controlling individual trajectories requires proving fine distributional facts about the binary digits of $3^s$ and sums $\sum 3^{K - i} 2^{S_i}$. This sits in the same notoriously hard class of problems as **Mahler's $3/2$ problem** (whether $\{(3/2)^n \bmod 1\}$ can stay inside $[0, 1/2)$) and **Furstenberg's $\times 2, \times 3$ conjecture** (classification of measures invariant under both $x \mapsto 2x$ and $x \mapsto 3x$ on $\mathbb{R}/\mathbb{Z}$).
3. **Algorithmic proximity to undecidability:** **Conway (1972)** proved that generalizing the Collatz map to piecewise-affine functions $g(n) = a_r n + b_r$ ($n \equiv r \pmod M$) is **Turing-complete**, making the halting problem ("does every orbit reach $1$?") formally undecidable in general — a result later sharpened by **Kurtz and Simon (2007)** to the exact universal halting problem for Collatz-like maps. Any proof of the $3n + 1$ conjecture must therefore exploit a special arithmetic rigidity specific to modulus $2$ and multiplier $3$ that fails for general piecewise-affine maps.

### Resolution Status of the Four Concrete Directions Originally Proposed Here

All four research directions originally proposed in Monograph 8 have now been **formally proved and Lean 4 kernel-verified** in Monographs 9–16:

1. **Higher-$m$ Steiner–Simons–de Weger & Unbounded-$m$ Exclusions in Lean 4 — PROVED & KERNEL-VERIFIED:**
   - [Monograph 9](09-universal-m-cycle-bounds-and-global-exclusions.md) proved the Universal Exponential Height Theorem ($2^{p^{m-1}K} \le (t_0 + 1)^{D_m(p,q)}$), Universal Fixed-$m$ Finiteness ($K < 2^{3m+45}$ for EVERY $m \ge 1$), unconditional $t_{\min} > 6000$, and global non-existence of ALL $1 \le m \le 6$ cycles.
   - [Monograph 13](13-certified-exponentiation-and-record-cycle-exclusions.md) introduced proof-carrying 192-bit binary exponentiation traces to formally verify **Hercher's (2023) exact `186,265,759,595`-step arbitrary-$m$ world record** under $2^{68}$, global $1 \le m \le 77$ ($2^{68}$) and $1 \le m \le 82$ ($2^{71}$).
   - [Monographs 16–20](20-matrix-lattice-modular-and-abc-barriers.md) then pushed ALL the way to the published world record and into unbounded-$m$ families: exact Mod-24 / Mod-5 / Mod-7 denominator locks and the **$21.69$-billion-digit denominator bound**; **100% unconditional unbounded-$m$ exclusion** of ALL balanced/Christoffel cycles, pure $m = K$ cycles, and same-sign Stern–Brocot $u^a v^b$ words plus Universal 2-Fold Dynamic Range; **LMN-alone exclusion of ALL straddling Stern–Brocot 2-block words $u^a v^b$** across the entire infinite tree; **renormalized $r$-block exclusions up to $r \le 4{,}000$**; **global $1 \le m \le 88$ ($2^{68}$) and WORLD RECORD MATCH $1 \le m \le 91$ ($2^{71}$)** via $s$-arc shell partitions; AND formal proofs of the **$m = 92$ polytope ceiling** and **squarefree ABC non-obstruction barrier**!
2. **$3$-Adic Fourier decay & spectral gaps for $\Psi$ in Lean 4 — PROVED & KERNEL-VERIFIED:**
   - [Monograph 10](10-3adic-spectral-gap-regeneration-and-fourier-decay.md) proved deterministic $r$-step $3$-adic memory erasure, a pure-$\mathbb{Z}$ Doeblin $\ell^1$ spectral gap $(1 - 2^{-(r-1)})^k$ on $(\mathbb{Z}/3^r\mathbb{Z})^\times$, exact Eisenstein 3-fiber norm contraction ($1/\sqrt{7} \approx 0.377964$ at $r=2$), and zero-axiom mod-9 exact stationary measures.
   - [Monograph 14](14-sharp-korec-3adic-fiber-vanishing-and-tao-cascade.md) proved exact all-orders $3$-adic fiber-sum vanishing, $k$-step renewal unrolling, sharp Korec contraction $\theta = 793/1000 = 0.793$, and the formal `PushforwardSkewBound` bridge to multi-stage sub-polynomial contraction $n^\varepsilon$.
3. **Dual $3\Delta - 1$ Shadow Orbit & Divergent-Orbit Obstructions — PROVED & KERNEL-VERIFIED:**
   - [Monograph 11](11-shadow-phase-duality-divergent-density-and-repunit-descent.md) proved exact Shadow Lattice Phase Duality ($\Delta_{N+k} - 1 = (3/2)^k(\Delta_N - 1)$, $\Delta_N > 1 + (2/3)^k(2^\ell - 1)$), the bounded-shadow halving cap ($2^\ell < B$), and natural density zero for divergent orbits.
   - [Monograph 15](15-omega-four-divergent-density-and-ultra-deep-repunits.md) proved the sharp **$> 63.09\%$ divergent odd-step floor** (within $0.00003$ of $\log_3 2$), the even-halving ceiling, and the exact **Dual-Shadow Divergence Dichotomy**.
4. **Sharpening $\omega(3^s)$ and Uniform Repunit Post-Peak Descent — PROVED & KERNEL-VERIFIED:**
   - [Monograph 11](11-shadow-phase-duality-divergent-density-and-repunit-descent.md) proved the uniform $2$-adic parity-prefix lock and $> 134{,}391\times$ collapse at $N = 63$.
   - [Monograph 15](15-omega-four-divergent-density-and-ultra-deep-repunits.md) proved the **complete elementary classification $\omega(3^s) \le 3 \iff s \in \{0, 1, 2, 4\}$ ($\omega(3^s) \ge 4$ for ALL $s \ge 5$)** and ultra-deep simultaneous post-peak repunit collapses up to $N = 255$ (**$> 2.24 \times 10^{12}\times$** for $u=1$, **$> 5.70 \times 10^{24}\times$** for $u=3$, **$> 1.07 \times 10^{19}\times$** for $u=5$).

See [Monograph 20 Section 3](20-matrix-lattice-modular-and-abc-barriers.md) for the updated master synthesis of the entire 20-monograph program and the two exact remaining open problems of the full Collatz Conjecture.
