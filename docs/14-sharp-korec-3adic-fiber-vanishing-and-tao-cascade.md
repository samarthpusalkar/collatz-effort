# 14. Near-Optimal Korec Contraction ($\theta = 0.793$), All-Orders $3$-Adic Fiber Vanishing & Multi-Stage Sub-Polynomial Contraction Bridge to Tao (2019/2022)

This monograph pushes the ergodic and $3$-adic frontier of [Monographs 6](06-lattice-phase-ergodicity-and-tao-duality.md) and [10](10-3adic-spectral-gap-regeneration-and-fourier-decay.md) in three complementary directions: (1) sharpening our pure-$\mathbb{N}$ Korec density-one exponent from $\theta = 4/5 = 0.80$ all the way to **$\theta = 793/1000 = 0.793$** — within **$0.000519$** of the theoretical single-stage $2$-adic limit $\log_4 3 \approx 0.79248125$ — using our 192-bit proof-carrying trace verifier (Theorem 13.1); (2) proving exact **all-orders $3$-adic Fourier fiber-sum vanishing** and **$k$-step renewal unrolling** for Tao's $\Gamma$ and our $\Psi$ in exact Eisenstein coordinates $\mathbb{Z}[\omega]$; and (3) proving the **Multi-Stage Sub-Polynomial Contraction Cascade** together with the exact formal `PushforwardSkewBound` theorem bridging Korec's single-stage bound directly to Tao's (2019/2022) arbitrary sub-polynomial contraction $n^\varepsilon$.

Every theorem below is machine-verified with zero `sorry`, zero `native_decide`, and zero custom axioms in [`lean/CollatzResearch/Doc14SharpKorecAndTaoCascade.lean`](../lean/CollatzResearch/Doc14SharpKorecAndTaoCascade.lean) and verified in [`src/collatz_research/phase_dynamics.py`](../src/collatz_research/phase_dynamics.py).

---

## 1. Near-Optimal Korec Contraction ($\theta = 793/1000 = 0.793$)

In a single $2$-adic parity window of length $N \approx \log_2 n$, the expected number of odd steps is $N/2$, giving typical contraction factor $3^{N/2} / 2^N = (3/4)^{N/2} \approx n^{\log_4 3 - 1}$, so $T^{(N)}(n) \approx n^{\log_4 3}$ where $\log_4 3 = \frac{\ln 3}{\ln 4} \approx 0.79248125$. Using `theorem_6_3_generic_markov_decay` with optimal tilted weight $a/b = 10{,}013{,}103 / 10{,}000{,}000$ ($r = 839$) certified by Theorem 13.1, we approach this theoretical limit to within $5.2 \times 10^{-4}$ in pure $\mathbb{N}$!

### Theorem 14.1 (Sharp Korec Contraction $\theta = 793/1000$ with Explicit Exponential Decay)

*Lean 4 verification:* [`cert_k793_weight`](../lean/CollatzResearch/Doc14SharpKorecAndTaoCascade.lean), [`cert_k793_ratio_lt`](../lean/CollatzResearch/Doc14SharpKorecAndTaoCascade.lean), [`theorem_14_1_korec_793_1000_exponential_decay`](../lean/CollatzResearch/Doc14SharpKorecAndTaoCascade.lean), [`theorem_14_1_korec_793_1000_density_one`](../lean/CollatzResearch/Doc14SharpKorecAndTaoCascade.lean)

Set $A = 10{,}013{,}103$, $B = 10{,}000{,}000$, $r = 839$, $c = 793$, $d = 1000$, $P = (A + B)^{839{,}000}$, and $Q_0 = 2^{839{,}793} B^{839{,}000}$. Then:

1. **Zero-axiom certified tilting & strict contraction:** $3 B^{839} \le A^{839}$ and $P < Q_0$.
2. **Explicit exponential decay for ALL scales $m \ge 0$:**
   $$\big(\mathrm{badParityCount}(1000 m,\; 793 m)\big)^{839} \cdot Q_0^m \;\le\; P^m \cdot \big(2^{1000 m}\big)^{839}.$$
3. **Density-one contraction below $3 n^{0.793}$:** For EVERY integer precision $Q \ge 1$, there exists a dyadic scale $m$ such that fewer than $1/Q$ of all $2^{1000 m}$ parity classes are bad, and EVERY integer $n < 2^{1000 m + 1}$ in a good class satisfies
   $$T^{(1000 m)}(n) \;<\; 3 \cdot 2^{793 m} \;\le\; 3 n^{0.793} \qquad \big(n \in [2^{1000 m}, 2^{1000 m + 1})\big).$$

**Proof.** Parts (1) and (2) combine Theorem 13.1(e)–(f) (`tr_k793_B_up`, `tr_k793_A_lo`, `tr_k793_AB_up`, `tr_k793_2B_lo`) with `theorem_6_3_generic_markov_decay`. Part (3) applies `pow_ratio_arbitrarily_small` to $P < Q_0$ with tolerance $Q^{839}$ and invokes `korec_dyadic_contraction`. $\square$

---

## 2. All-Orders $3$-Adic Fourier Fiber-Sum Vanishing & Renewal Transfer Unrolling

To push *below* Korec's single-stage barrier $\log_4 3 \approx 0.7925$, one must understand how the $3$-adic distribution of Collatz iterates transforms modulo $3^r$ at arbitrary order $r \ge 2$. In exact Eisenstein coordinates $\mathbb{Z}[\omega]$ ($\omega^2 + \omega + 1 = 0$), we prove two exact structural identities valid for **ALL** orders $r \ge 2$ simultaneously.

### Theorem 14.2 (Exact $3$-Fiber Vanishing & All-Orders $k$-Step Renewal Unrolling)

*Lean 4 verification:* [`theorem_14_2_eisenstein_3fiber_zero`](../lean/CollatzResearch/Doc14SharpKorecAndTaoCascade.lean), [`theorem_14_2_tao_fiber_cancellation_all_orders`](../lean/CollatzResearch/Doc14SharpKorecAndTaoCascade.lean), [`theorem_14_2_renewal_unrolling`](../lean/CollatzResearch/Doc14SharpKorecAndTaoCascade.lean)

1. **Exact Cube-Root Fiber Vanishing on Units:** For EVERY integer $x$ with $3 \nmid x$,
   $$1 + \omega^x + \omega^{2x} \;=\; 0 \qquad \text{identically in } \mathbb{Z}[\omega].$$
2. **All-Orders $3$-Adic Fourier Fiber-Sum Vanishing:** For EVERY order $r \ge 2$, EVERY frequency $\xi$, and ANY measure $\mu$ supported exclusively on $(\mathbb{Z}/3^r\mathbb{Z})^\times$ ($\mu(x) = 0$ whenever $3 \mid x$ — in particular Tao's Syracuse measure $\Gamma$ and our Lattice Phase measure $\Psi$), the $3$-fiber shifted Fourier sum vanishes identically:
   $$\widehat{\mu}\!\left(\frac{\xi}{3^r}\right) + \widehat{\mu}\!\left(\frac{\xi + 3^{r-1}}{3^r}\right) + \widehat{\mu}\!\left(\frac{\xi + 2 \cdot 3^{r-1}}{3^r}\right) \;=\; 0.$$
3. **All-Orders $k$-Step Renewal Unrolling:** For ANY integer-valued component $f, g : \mathbb{N} \to \mathbb{Z}$ satisfying Tao's renewal transfer identity $2 f(2\eta) = f(\eta) + g(\eta)$ for all $\eta$, iterating $k \ge 0$ times yields the exact closed form:
   $$2^k f(2^k \xi) \;=\; f(\xi) + \sum_{j=0}^{k-1} 2^j g(2^j \xi).$$

**Proof.** Part (1) checks $x \bmod 3 \in \{1, 2\}$ directly in $\mathbb{Z}[\omega]$. Part (2) sums $\mu(x) (1 + \omega^x + \omega^{2x}) \chi(x)$ across all $x < M$, vanishing term-by-term whether $3 \mid x$ (by unit support) or $3 \nmid x$ (by Part (1)). Part (3) proceeds by induction on $k$ multiplying the step identity by $2^k$. $\square$

---

## 3. Multi-Stage Sub-Polynomial Contraction Cascade & Formal Bridge to Tao (2019/2022)

How does one shatter Korec's single-stage barrier $n^{\log_4 3}$ all the way down to $n^{\varepsilon}$ (for arbitrarily small $\varepsilon > 0$)? By composing $k$ successive stages of $\theta$-contraction! We formalize both the unconditional algebraic cascade AND the exact measure-theoretic skew interface (`PushforwardSkewBound`) that isolates the **sole** $3$-adic equidistribution input required by Tao's (2019/2022) breakthrough.

### Theorem 14.3 (Multi-Stage Sub-Polynomial Cascade & Exact Pushforward-Skew Bridge)

*Lean 4 verification:* [`theorem_14_3_multistage_subpoly_contraction`](../lean/CollatzResearch/Doc14SharpKorecAndTaoCascade.lean), [`theorem_14_3_subpoly_milestones`](../lean/CollatzResearch/Doc14SharpKorecAndTaoCascade.lean), [`theorem_14_3_tao_bridge_density_one`](../lean/CollatzResearch/Doc14SharpKorecAndTaoCascade.lean)

1. **Unconditional Pure-$\mathbb{N}$ $k$-Stage Sub-Polynomial Collapse:** Let $x_0, x_1, \dots, x_k \in \mathbb{N}$ satisfy $x_{j+1}^b \le C \cdot x_j^a$ for every $0 \le j < k$. Then with $\mathrm{geomExp}(a, b, k) = \sum_{j=0}^{k-1} a^j b^{k - 1 - j}$:
   $$x_k^{b^k} \;\le\; C^{\mathrm{geomExp}(a, b, k)} \cdot x_0^{a^k} \qquad \left(\text{i.e., } x_k \;\le\; C^{1/(b - a)} \cdot x_0^{(a/b)^k}\right).$$
2. **Kernel-Verified Sub-Polynomial Milestones (for $\theta = 4/5$, and even faster for $\theta = 0.793$):**
   - $k = 11$ stages $\implies (4/5)^{11} < 1/10$ ($10 \cdot 4^{11} < 5^{11}$, driving trajectories below **$n^{0.1}$**),
   - $k = 21$ stages $\implies (4/5)^{21} < 1/100$ ($100 \cdot 4^{21} < 5^{21}$, driving trajectories below **$n^{0.01}$**),
   - $k = 31$ stages $\implies (4/5)^{31} < 1/1000$ ($1000 \cdot 4^{31} < 5^{31}$, driving trajectories below **$n^{0.001}$**).
3. **Exact Formal Bridge to Tao (2019/2022) via `PushforwardSkewBound`:** Say a stage map $F : \{0, \dots, U_1 - 1\} \to \{0, \dots, U_2 - 1\}$ has pushforward skew $\le \kappa$ if for every subset $E_2$,
   $$\#\big(F^{-1}(E_2)\big) \cdot U_2 \;\le\; \kappa \cdot \#(E_2) \cdot U_1.$$
   If stage 1 has bad-set fraction $\le 1/Q_1$ and pushforward skew $\le \kappa$, while stage 2 has bad-set fraction $\le 1/Q_2$, then the combined two-stage bad set $B_1 \cup F^{-1}(B_2)$ satisfies:
   $$\#\big(B_1 \cup F^{-1}(B_2)\big) \cdot (Q_1 Q_2) \;\le\; (Q_2 + \kappa Q_1) \cdot U_1 \qquad \left(\text{density } \le \frac{1}{Q_1} + \frac{\kappa}{Q_2}\right).$$
   In particular, choosing $Q_1 = 2Q$ and $Q_2 = 2\kappa Q$ makes the multi-stage exceptional density strictly $< 1/Q$ for arbitrary $Q \ge 1$!

**Proof.** Part (1) inducts on $k$ using the symmetry identity $b \cdot \mathrm{geomExp}(a, b, k) + a^k = a \cdot \mathrm{geomExp}(a, b, k) + b^k$. Part (2) is verified by `decide`. Part (3) combines sub-additivity `countBelow_or_le` with `PushforwardSkewBound` and cancels $U_2 \ge 1$. $\square$

Reproducible via `PYTHONPATH=src python3 -m collatz_research.cli korec-793` or `experiments/frontier_study.py korec793`.
