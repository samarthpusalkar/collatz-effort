# 11. Shadow Phase Duality, Divergent-Orbit Parity Density & Universal Repunit Post-Peak Descent

This monograph executes the third and fourth frontier directions from [Monograph 8](08-2adic-log-stabilization-omega-and-barriers.md): lifting our divergent-orbit dual residual $\Delta_N > 1$ (Theorem 8.3) to an exact **Shadow Lattice Phase Duality** across full upward/downward phases $(k, \ell)$, proving an unconditional exact **$> 63\%$ odd-step parity-density floor** and **natural density zero** for all divergent / non-contracting orbits, and discovering a fast modular quadratic recurrence that proves **simultaneous uniform $> 134{,}391\times$ ($\approx 134{,}392\times$) post-peak collapse** for ALL infinitely many Mersenne-power repunits $2^{2^a} - 1$ and paired odd repunits $2^{2^a - 1} - 1$ ($a \ge 62$).

Every theorem below is machine-verified with zero `sorry` and zero custom axioms in [`lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean`](../lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean) and computationally verified in [`src/collatz_research/phase_dynamics.py`](../src/collatz_research/phase_dynamics.py).

---

## 1. Exact Shadow Lattice Phase Duality & Bounded-Shadow Halving Obstruction

Recall from Theorem 8.3 that for any orbit $x_N = T^{(N)}(x)$ ($x \ge 1$) strictly dominated by a rational exponential ray $q \cdot 2^N x_N < p \cdot 3^{K_N(x)}$ for all $N \ge 0$, the integer **dual residual** is

$$R_N := p \cdot 3^{K_N(x)} - q \cdot 2^N x_N, \qquad \Delta_N := \frac{R_N}{q \cdot 2^N} > 1.$$

Under Theorem 8.3, $R_N$ obeys the exact dual recurrence $R_{N+1} = R_N$ on even steps and $R_{N+1} = 3 R_N - q \cdot 2^N$ on odd steps (equivalently $\Delta_{N+1} = \Delta_N / 2$ on even steps and $\Delta_{N+1} = (3 \Delta_N - 1) / 2$ on odd steps). Remarkably, just as the primal Collatz odd step preserves $x + 1 \mapsto \frac{3}{2}(x + 1)$ across consecutive odd steps (Theorem 1.3), the shadow residual preserves **$\Delta_N - 1 \mapsto \frac{3}{2}(\Delta_N - 1)$** across consecutive odd steps — an exact mirror-image lattice duality!

### Theorem 11.1 (Exact Shadow Lattice Phase Duality & Bounded-Shadow Halving Obstruction)

*Lean 4 verification:* [`theorem_11_1_shadow_upward_collapse`](../lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean), [`theorem_11_1_shadow_phase_law`](../lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean), [`theorem_11_1_bounded_shadow_caps_halvings`](../lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean)

Let $x \ge 1$, $q \ge 1$, and suppose $q \cdot 2^M T^{(M)}(x) < p \cdot 3^{K_M(x)}$ holds for all $M \ge 0$. Consider ANY phase $(k, \ell)$ starting at step $N$ consisting of $k$ consecutive odd steps ($T^{(N+j)}(x)$ odd for $0 \le j < k$) followed by $\ell$ consecutive even halvings ($T^{(N+k+j)}(x)$ even for $0 \le j < \ell$). Then:

1. **Exact Upward Shadow Collapse (Mirror of Theorem 1.3):**
   $$R_{N + k} - q \cdot 2^{N + k} \;=\; 3^k \big(R_N - q \cdot 2^N\big), \qquad \text{equivalently} \qquad \Delta_{N + k} - 1 \;=\; \left(\frac{3}{2}\right)^{\!k} (\Delta_N - 1).$$
2. **Full Shadow Phase Law & Sharp Phase Lower Bound:**
   $$R_{N + k + \ell} \;=\; 3^k \big(R_N - q \cdot 2^N\big) + q \cdot 2^{N + k},$$
   and strictly:
   $$q \cdot 2^{N + k} (2^\ell - 1) \;<\; 3^k \big(R_N - q \cdot 2^N\big), \qquad \text{equivalently} \qquad \Delta_N \;>\; 1 + \left(\frac{2}{3}\right)^{\!k} (2^\ell - 1).$$
3. **Bounded-Shadow Halving Obstruction:** If $\Delta_M \le B$ uniformly for all $M \ge 0$ (i.e., $R_M \le B \cdot q \cdot 2^M$), then EVERY phase $(k, \ell)$ along the entire orbit satisfies BOTH:
   $$2^\ell \;<\; B \qquad \text{and} \qquad 2^k (2^\ell - 1) \;<\; 3^k (B - 1).$$

**Proof.**
1. By induction on $k$: at each odd step $N + j$, Theorem 8.3 gives $R_{N+j+1} = 3 R_{N+j} - q \cdot 2^{N+j}$ while $q \cdot 2^{N+j+1} = 2 (q \cdot 2^{N+j})$, hence
   $$R_{N+j+1} - q \cdot 2^{N+j+1} = 3 R_{N+j} - 3 q \cdot 2^{N+j} = 3 \big(R_{N+j} - q \cdot 2^{N+j}\big),$$
   which is exact in $\mathbb{N}$ because $R_{N+j} > q \cdot 2^{N+j}$ by Theorem 8.3(2).
2. Along the $\ell$ consecutive even steps starting at $N + k$, Theorem 8.3(1) keeps $R_{N + k + j} = R_{N + k}$ constant, establishing the phase identity. Applying Theorem 8.3(3) (peak amplification) at index $N + k$ gives $2^\ell \cdot q \cdot 2^{N + k} < R_{N + k} = 3^k (R_N - q \cdot 2^N) + q \cdot 2^{N + k}$; subtracting $q \cdot 2^{N + k}$ yields $q \cdot 2^{N+k}(2^\ell - 1) < 3^k (R_N - q \cdot 2^N)$.
3. Combining $2^\ell \cdot q \cdot 2^{N+k} < R_{N+k} \le B \cdot q \cdot 2^{N+k}$ cancels $q \cdot 2^{N+k} > 0$ to yield $2^\ell < B$. Substituting $R_N - q \cdot 2^N \le (B - 1) q \cdot 2^N$ into Part (2) and canceling $q \cdot 2^N > 0$ gives $2^k(2^\ell - 1) < 3^k(B - 1)$. $\square$

| Primal Lattice Phase $(k, \ell)$ (Monographs 1 & 7) | Dual Shadow Phase $(k, \ell)$ (Monographs 8 & 11) |
|---|---|
| Odd step: $x + 1 \mapsto \frac{3}{2}(x + 1)$ | Odd step: $\Delta - 1 \mapsto \frac{3}{2}(\Delta - 1)$ |
| Upward collapse: $x_{N+k} + 1 = (3/2)^k (x_N + 1)$ | Upward collapse: $\Delta_{N+k} - 1 = (3/2)^k (\Delta_N - 1)$ |
| Even halving: $x \mapsto x / 2$ | Even halving: $\Delta \mapsto \Delta / 2$ |
| Positivity barrier: $x_M \ge 1$ | Dominance barrier: $\Delta_M > 1$ (strictly!) |
| Peak requirement: $2^\ell \mid (3^k(x_N + 1) - 2^k)$ | Peak requirement: $\Delta_N > 1 + (2/3)^k(2^\ell - 1)$ |

**Structural significance:** Any hypothetical divergent orbit whose shadow residual remains bounded ($\Delta_M \le B$) can NEVER experience a single deep even cascade ($2^\ell \ge B$) anywhere along its infinite trajectory — its $2$-adic valuation drops are permanently truncated, directly obstructing the ergodic geometric($1/2$) distribution of $\ell$.

---

## 2. Divergent-Orbit Exact Parity-Density Bound & Natural Density Zero

Every divergent orbit $\lim_{n \to \infty} T^{(n)}(x) = \infty$ must eventually remain permanently above any finite floor $M$ (in particular $M = 1000$) and hit infinitely many record highs $T^{(n)}(x) \ge x$. We prove in pure $\mathbb{N}$ that this forces the odd-step density $K_n(x) / n$ strictly above $\log_3 2 \approx 0.630930$ (explicitly $> 63/100$ at floor $M = 1000$) and places all divergent / non-contracting orbits inside a set of natural density $0$.

### Theorem 11.2 (Multiplicative Floor Bound, $> 63\%$ Odd-Step Density Floor & Density Zero)

*Lean 4 verification:* [`theorem_11_2_trajectory_growth_bound`](../lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean), [`theorem_11_2_divergent_parity_density`](../lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean), [`theorem_11_2_divergent_gt_63_percent`](../lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean), [`theorem_11_2_divergent_density_zero`](../lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean)

1. **Multiplicative Trajectory Growth Bound Above Floor $M$:** If $T^{(j)}(x) \ge M \ge 1$ for all $0 \le j < n$, then with $K_n = K_n(x)$ denoting the number of odd steps in $0 \le j < n$:
   $$2^n \cdot M^{K_n} \cdot T^{(n)}(x) \;\le\; (3M + 1)^{K_n} \cdot x.$$
2. **Exact Non-Decreasing Parity-Density Inequality & $> 63\%$ Floor:** If additionally $x \ge 1$ and $T^{(n)}(x) \ge x$, then
   $$2^n \cdot M^{K_n} \;\le\; (3M + 1)^{K_n} \qquad \Longleftrightarrow \qquad \frac{K_n}{n} \;\ge\; \frac{\ln 2}{\ln(3 + 1/M)}.$$
   In particular, for $M = 1000$ and ANY block length $n = 100 r$ ($r \ge 1$) with $T^{(100r)}(x) \ge x$ and $T^{(j)}(x) \ge 1000$ ($0 \le j < 100 r$):
   $$K_{100 r}(x) \;>\; 63 r \qquad \text{(strictly more than } 63\% \text{ odd steps!).}$$
3. **Natural Density Zero of Divergent / Non-Contracting Orbits:** For EVERY integer tolerance $Q \ge 1$, there exists a dyadic scale $m$ such that fewer than $1/Q$ of all $2^{5m}$ residue classes modulo $2^{5m}$ are "bad" (`Q * badParityCount (5*m) (4*m) < 2^(5*m)`), and EVERY integer $n < 2^{5m + 1}$ whose orbit fails to drop strictly below $3 \cdot 2^{4m} \le 3 n^{4/5}$ within $5m$ steps MUST belong to a bad parity class.

**Proof.**
1. Induct on $n$. At an even step $T^{(n)}(x) = 2u$, multiplying the left side by $2$ while replacing $2u$ by $u$ leaves the inequality unchanged. At an odd step $y = T^{(n)}(x) \ge M$, we have $M(3y + 1) \le (3M + 1)y$ (since $M \le y$), so multiplying by $2M$ and replacing $y$ by $(3y + 1)/2$ multiplies the right side by at most $3M + 1$.
2. Cancel $x \ge 1$ from $2^n M^{K_n} x \le 2^n M^{K_n} T^{(n)}(x) \le (3M + 1)^{K_n} x$. For $M = 1000$, Lean verifies `floor1000_density_cert` directly in the kernel:
   $$3001^{63} \;<\; 2^{100} \cdot 1000^{63} \qquad \left(\text{ratio } \approx 0.922058 < 1\right).$$
   Raising to the $r$-th power gives $3001^{63r} < 2^{100r} \cdot 1000^{63r}$. If $K_{100r} \le 63r$, multiplying $2^{100r} \cdot 1000^{K_{100r}} \le 3001^{K_{100r}}$ by $1000^{63r - K_{100r}} \le 3001^{63r - K_{100r}}$ produces the contradiction $2^{100r} \cdot 1000^{63r} \le 3001^{63r} < 2^{100r} \cdot 1000^{63r}$.
3. Combine Theorem 6.5 (Korec $\theta = 4/5$ density-one) with `korec_dyadic_contraction`: any integer in a non-bad parity class with $n < 2^{5m+1}$ satisfies $T^{(5m)}(n) < 3 \cdot 2^{4m}$. $\square$

---

## 3. Universal $2$-Adic Post-Peak Collapse for Infinite Repunit Families

In Theorem 8.1, we proved that for every odd $u \ge 1$ and $a \ge 1$, the post-decay state of the repunit $2^{2^a u} - 1$, namely

$$X_a(u) = \frac{3^{2^a u} - 1}{2^{a + 2}},$$

satisfies the exact quadratic recurrence $X_{a+1}(u) = X_a(u) + 2^{a+1} X_a(u)^2$ and stabilizes $2$-adically onto the $2$-adic integer $\frac{u}{4} \log_2(3) \in \mathbb{Z}_2$ at rate $X_{a+d}(u) \equiv X_a(u) \pmod{2^{a+1}}$.

Because the $N$-step parity vector $\Phi_N(x)$ depends ONLY on $x \bmod 2^N$ (Theorem 6.2), **every** $X_a(u)$ with $a \ge N - 1$ shares the EXACT SAME first $N$ parity bits as the single reduced integer $X_{N-1}(u) \bmod 2^N$! Moreover, we do NOT need to compute the astronomical integer $3^{2^{N-1} u}$ to find $X_{N-1}(u) \bmod 2^N$: we simply run the modular quadratic recurrence `postDecayMod` in $N - 1$ modular squarings modulo $2^N$:

$$\mathrm{postDecayMod}(M, 1, u) = \left(\frac{9^u - 1}{8}\right) \bmod 2^M, \qquad \mathrm{postDecayMod}(M, a + 1, u) = \Big(p + 2^{a+1} p^2\Big) \bmod 2^M.$$

### Theorem 11.3 (Uniform $2$-Adic Parity-Prefix Lock & Simultaneous $> 134{,}391\times$ Post-Peak Collapse)

*Lean 4 verification:* [`postDecayOdd_mod_eq_postDecayMod`](../lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean), [`theorem_11_3_repunit_uniform_parity_lock`](../lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean), [`theorem_11_3_mersenne_power_post_peak_collapse`](../lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean), [`theorem_11_3_paired_repunits_hit_postDecayOdd`](../lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean)

1. **Exact Modular Recurrence & Uniform Parity-Prefix Lock:** For EVERY odd $u \ge 1$, EVERY $N \ge 2$, and EVERY $a \ge N - 1$, let $X_0 = \mathrm{postDecayMod}(N, N - 1, u)$ and $K = K_N(X_0)$. Then:
   - $X_a(u) \bmod 2^N = X_0$,
   - $\Phi_N(X_a(u)) = \Phi_N(X_0)$ and $K_N(X_a(u)) = K$, and
   - $2^N \cdot T^{(N)}(X_a(u)) < 3^K \cdot X_a(u) + 3^K \cdot 2^N$.
2. **Simultaneous Universal Post-Peak Collapse for Infinitely Many Repunits:** For ALL $a$ above each threshold, **BOTH** the even Mersenne-power repunit $2^{2^a} - 1$ **AND** the paired odd repunit $2^{2^a - 1} - 1$ coalesce at odd step $2^a$ onto $X_a(1)$ (via Theorem 3.6 Odd–Even Pairing) and immediately undergo the following kernel-verified guaranteed drops:

| Prefix Length $N$ | Valid for ALL $a \ge$ | Reduced Seed $X_0 = X_{N-1}(1) \bmod 2^N$ | Exact Odd Steps $K$ | Multiplier $3^K / 2^N$ | Guaranteed Collapse Factor $2^N / 3^K$ |
|---:|---:|---:|---:|---:|---:|
| $3$ | $2$ | $5$ | $1$ | $3 / 8$ | **$2.667\times$** |
| $9$ | $8$ | $61$ | $4$ | $81 / 512$ | **$6.321\times$** |
| $21$ | $20$ | $309{,}821$ | $9$ | $19{,}683 / 2{,}097{,}152$ | **$106.546\times$** |
| **$63$** | **$62$** | **$3{,}076{,}484{,}905{,}692{,}346{,}941$** | **$29$** | **$68{,}630{,}377{,}364{,}883 / 2^{63}$** | **$> 134{,}391\times$ ($\approx 134{,}392\times$)** |

**Proof.** Induction on $a \ge 1$ using Theorem 8.1(1) proves $X_a(u) \bmod 2^M = \mathrm{postDecayMod}(M, a, u)$ (`postDecayOdd_mod_eq_postDecayMod`). Combining Theorem 8.1(2) ($X_a(u) \equiv X_{N-1}(u) \pmod{2^N}$ for $a \ge N - 1$) with `parityVec_mod` and `trajectory_equation` proves Part (1). For Part (2), Lean evaluates `oddStepsCount N (postDecayMod N (N - 1) 1)` in under 1 millisecond via `decide` for $N \in \{3, 9, 21, 63\}$, yielding $K \in \{1, 4, 9, 29\}$. Finally, Theorem 3.6 directly maps both $2^{2^a - 1} - 1$ and $2^{2^a} - 1$ to $X_a(1)$ at odd step $2^a$. $\square$

> **Honest Quantitative Perspective on Repunit Descent:** Notice the subtle scale gap that remains open! For $2^{2^a} - 1$, the upward lattice collapse multiplies the state by $\approx (3/2)^{2^a}$ (exponential in $2^a$), whereas the $2$-adic stabilization lock fixes the first $a + 1$ bits of $X_a(1)$ — delivering a multiplicative drop of at most $\approx (2/\sqrt{3})^{a+1}$ (polynomial in $2^a$, though arbitrarily large as $a \to \infty$!). Proving full descent of $2^{2^a} - 1$ back below itself requires controlling the trajectory across $\Theta(2^a)$ steps *beyond* the $2$-adic stabilization horizon $a + 1$, where the digits depend on the exact global base-$2$ expansion of $3^{2^a}$ (the same irreducible $\omega(3^s)$ / $2$-adic mixing frontier identified in Monographs 4 and 8).

Reproducible via `PYTHONPATH=src python3 -m collatz_research.cli repunit-drop --u 1` or `experiments/frontier_study.py repunit-drop`.
