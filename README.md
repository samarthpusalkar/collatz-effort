# Collatz Conjecture Structural Research

**Lattice Geometry, Binary Carry Algebra, 2-Adic Wave Dynamics, Tao 3-Adic Duality, Dual Lattice Cycles & Lean 4 Formal Verification**

*Author: Samarth Pusalkar (2020–2026)*

This repository unifies six years of independent mathematical notes, handwritten lattice constructions, algebraic proofs, a **pure Lean 4 formal verification library (zero `sorry`, zero custom axioms)**, zero-dependency Python verification scripts, and interactive visualizations studying the structural dynamics of the Collatz ($3n + 1$) map.

> **Scientific Integrity Note:** The full Collatz Conjecture remains an **open problem in mathematics**. Every theorem listed in the index below (Theorems **1.1–28.4**, **248 kernel-audited theorems** across **42,050 lines of pure Lean 4**) is formally proved and verified in Lean 4 with **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms** (with global fixed-$m$, Stern–Brocot, localized Christoffel, and symbolic-dynamical/delocalization exclusions in Theorems 7.4, 9.2(4), 9.4, 13.3, 18.1(c), 18.3, 19.2, 21.2, 21.3(a), 22.3(a), 22.3(c), 23.1(d–e), 23.2(b–c), 23.3(b), 23.4(b), 24.1(b), 24.2(b), 24.3(b), and 24.4(b) explicitly parameterized by the published Laurent–Mignotte–Nesterenko 1995 bound, Theorems 12.1(3), 13.2(2), 13.3, 16.3, 18.3, 19.2, 21.2, 21.3(a), 22.3(b–c), 23.1(d–e), 23.2(b–c), 23.3(b), 23.4(b), 24.1(b), 24.2(b), 24.3(b), and 24.4(b) explicitly parameterized by published computational floors $2^{68}, 2^{71}$, Theorem 20.2(b) explicitly parameterized by `ExplicitABC_10`, and Theorem 21.3(a)'s 5-level $1 \le m \le 96$ theorem explicitly parameterized by `DoubleStepClearance 184/289/455 (2^71)` which are exhaustively verified in zero-dependency Python). [Monograph 21](docs/21-iterated-double-step-tower-and-world-record-m93.md) surpasses Hercher's (2023) peer-reviewed published record $1 \le m \le 91$ to prove **$1 \le m \le 93$** 100% inside Lean 4's pure zero-Mathlib kernel (and $m \le 96$ parameterized; noting also the recent 2026 preprint frontier up to $m \le 100$ in `arXiv:2612.00599`), [Monographs 22–24](docs/24-height-slice-local-complexity-and-uncertainty-principle.md) attack **arbitrary unbounded $m \ge 1$** via 2-IET Rigidity, Universal Rotated Stern–Brocot Determinants, Microscopic Local-Scale Complexity, Multi-Valley Amplification, the Complexity–Discrepancy Uncertainty Principle, and Unbounded-Alphabet Syracuse Complexity, and [Monographs 25–28](docs/28-fast-growing-divergent-orbit-barriers.md) prove **100% unconditionally** (ZERO LMN, ZERO Barina!) Global Bivariate & $(p, q)$-adic Diophantine Solutions, Divergent-Orbit Symbolic Complexity ($\alpha_{\mathrm{div}}(p,q) = \alpha_{\mathrm{cycle}}(p,q) - 1$; $\ge 1.70 L$ for Collatz), the Divergent-Orbit Growth–Complexity Uncertainty Principle, Universal $(p, q)$-Adic Injectivity, Exact Mod-12 Forbidden Cycle Transitions, Exact Cycle Moments + High-Altitude Compression, and Fast-Growing Divergent-Orbit Barriers (Odd-Run Ceiling, Floor-Bounded Fast-Growth Density, Universal $2$-Adic Chernoff Extinction, and Exclusion of Uniformly $\le 1$-Even-Step Divergent Orbits)!

---

## Research Narrative

The work progresses through **twenty-eight** tightly connected monographs that bridge the original 2020 lattice geometry directly to modern $2$-adic, $3$-adic, spectral, ergodic, geometric (IET), symbolic-dynamical, and global bivariate / $(p, q)$-adic Diophantine theory:

1. **[Lattice Perspective (2020 Handwritten Notes)](docs/01-lattice-perspective.md):** Embeds integers on the lattice $g(x, -y) = 2^x(y + 1) - 1$, where the shortened odd step $(3t + 1)/2$ acts as a simple affine walk $(x, -y) \mapsto (x - 1, -(3y + 2))$ collapsing to $H(x, -y) = 3^x(y + 1) - 1$ in $2x$ standard steps. Contrasts this with the bijective $2$-adic odd-part matrix $M(r, c) = (2r + 1) \cdot 2^c$.
2. **[Binary Carry Algebra for $3x$](docs/02-binary-carry-algebra.md):** Formalizes the local binary expansion of contiguous `1`-blocks ($3G = \texttt{101}\cdots\texttt{101}_2$) and resolves inter-block carries into parallel bitwise operators (`partial_sum`, `first_order_carry`, `carry_collision`, `second_carry`).
3. **[Binary Structural Dynamics](docs/03-structural-dynamics.md):** Proves the Right-$k$ Countdown, Alternating Annihilation, the $\mathrm{rk}=1$ Division Law, the **Repunit Odd–Even Pairing Theorem** (exact coalescence of $2^k - 1$ and $2^{k+1} - 1$ at odd step $k + 1$ for every odd $k \ge 3$), the **Exact All-Singleton Preimage Characterization** of repunits, and the complete $2$-adic alternation law for isolated blocks under pure $3^s$ growth.
4. **[Unshifted Block Decomposition & Countdown Popcount](docs/04-decomposition-and-popcount.md):** Eliminates bit-shifting via $U_{n+1} = 3U_n + \mathrm{LSB}(U_n)$ to separate inert non-rightmost blocks ($G_i \cdot 3^t$) from the active rightmost block, proves exact collision timing, derives the exact countdown popcount $\omega(C^{(s)}(2^k - 1)) = \omega(3^s) + k - s - 1$, and pinpoints the irreducible $\omega(3^s)$ barrier ([OEIS A011754](https://oeis.org/A011754)).
5. **[Base-Agnostic Algebra, Binomial Waves & Density Laws](docs/05-base-agnostic-wave-model.md):** Strips away base-$2$ digits via boundary sums $\sum (2^{U_i} - 2^{L_i})$, connects $3^S = (2+1)^S$ to binary carry resolution over Pascal's triangle, constructs an implicit $2$-adic Diophantine trajectory encoding for $2^k - 1$, and proves exact window periodicity ($t = 2^{l-2}$ verified up to $l = 100$) and period-averaged bit densities (including the exact $\bmod 8$ invariant fixing bits $0$ and $2$).
6. **[Lattice Phase Ergodicity, Constructive Terras–Korec Density-One & Exact 3-Adic Tao Duality](docs/06-lattice-phase-ergodicity-and-tao-duality.md):** Introduces the **Lattice Phase Map** $P(t)$, proves exact $(2,3)$-adic valuation conservation $\nu_3(2^\ell P(t)+1) = \nu_2(t+1)+\nu_3(t+1)$, proves the exact parity bijection $\Phi_N$, derives pure-$\mathbb{N}$ constructive proofs of **Terras (1976)** and **Korec (1994, $\theta = 4/5 = 0.80$)** density-one theorems, and proves the **exact operator-algebraic half-shift duality** $\Psi \stackrel{d}{=} 2^{-1}\Gamma$ connecting $P(t)$ directly to **Terence Tao's (2019/2022)** $3$-adic Syracuse measure.
7. **[Dual Lattice $m$-Cycle Theory, Baker-Free Repunit Exclusions & Steiner 1-Cycle Bounds](docs/07-dual-lattice-cycles-and-steiner-bounds.md):** Derives the exact **Dual Lattice $m$-Cycle Equation** for arbitrary $m \ge 1$ (unifying the $\mathbb{Z}^+$ and $\mathbb{Z}^-$ cycles $1, -5, -17$ via $|y_0+1|=1$), proves unconditional Baker-free exclusions for multiples of $3$ and all repunit $1$- and $2$-cycles, constructs a pure-$\mathbb{N}$ two-convergent certificate ruling out **all Collatz 1-cycles for $2 \le k \le 15600$**, formalizes **Steiner's (1977) Global 1-Cycle Theorem** via LMN (1995), and analyzes the arbitrary-$m$ divisibility barrier.
8. **[2-Adic Logarithmic Stabilization, Elementary $\omega(3^s)$ Bounds, Divergent-Orbit Duality & The Open Frontier](docs/08-2adic-log-stabilization-omega-and-barriers.md):** Proves the exact post-decay quadratic recurrence $X_{a+1} = X_a + 2^{a+1} X_a^2$ stabilizing $2$-adically onto $\frac{u}{4}\log_2(3)$ (with a Mod-16 lock forcing $\tau_2 = 3$ for all $a \ge 3$), formalizes **Gersonides's (1343) Theorem** to prove $\omega(3^s) \ge 3$ ($s \ge 3$) and $\omega(3^s) \ge 4$ (odd $s \ge 3$), proves the **Dual $3\Delta - 1$ Recurrence & Strict $\Delta_N > 1$ Barrier Theorem** for divergent orbits via Theorem 1.3(3), and maps the exact open frontier.
9. **[Universal $m$-Cycle Exponential Height Bounds & Global Exclusions for $1 \le m \le 6$](docs/09-universal-m-cycle-bounds-and-global-exclusions.md):** Proves the 5-line **Universal Exponential Height Theorem** ($2^{p^{m-1} K} \le (t_0 + 1)^{D_m(p,q)}$, within $0.03\%$ of optimal for $(41,65)$), the **Universal Fixed-$m$ Finiteness Theorem** ($K < 2^{3m+45}$ for every $m \ge 1$), unconditional stopping-time verification $t_{\min} > 6000$, and via a 3-zone Farey-mediant convergent cascade proves the **complete global non-existence of ALL non-trivial $1$-, $2$-, $3$-, $4$-, $5$-, and $6$-cycles** in $\mathbb{N}^+$ (unifying Steiner 1977, Simons 2005, and Simons–de Weger 2005 for $1 \le m \le 6$).
10. **[$3$-Adic Regeneration, Doeblin Spectral Gap & Exact Eisenstein 3-Fiber Fourier Contraction](docs/10-3adic-spectral-gap-regeneration-and-fourier-decay.md):** Proves deterministic $r$-step $3$-adic regeneration & memory erasure ($\mathrm{rk}(t) \ge r \implies 3^r \mid (2^\ell P(t) + 1)$), $r$-step collapse of $S_1$, a pure-$\mathbb{Z}$ **Doeblin $\ell^1$ Total-Variation Spectral Gap** giving contraction $\le (1 - 2^{-(r-1)})^k$ on $(\mathbb{Z}/3^r\mathbb{Z})^\times$, exact $3$-adic LTE for $2 \bmod 3^r$, the **Eisenstein 3-Fiber Contraction Identity** $\mathrm{N}(X^2 + X\omega + \omega^2) = (X-1)^2(X^2+X+1)$ (yielding $1/\sqrt{7} \approx 0.377964$ at $r=2$, within $0.01\%$ of exact $0.377924$), and zero-axiom mod-9 exact stationary measures.
11. **[Shadow Phase Duality, Divergent-Orbit Parity Density & Universal Repunit Post-Peak Descent](docs/11-shadow-phase-duality-divergent-density-and-repunit-descent.md):** Proves exact **Shadow Lattice Phase Duality** ($\Delta_{N+k} - 1 = (3/2)^k(\Delta_N - 1)$, $\Delta_N > 1 + (2/3)^k(2^\ell - 1)$) and the bounded-shadow halving obstruction ($2^\ell < B$), proves the exact **$> 63\%$ odd-step parity-density floor** and natural density zero for divergent orbits, and constructs a fast modular quadratic recurrence proving **simultaneous uniform $> 134{,}391\times$ ($\approx 134{,}392\times$) post-peak collapse** for ALL infinitely many Mersenne-power repunits $2^{2^a} - 1$ and paired odd repunits $2^{2^a - 1} - 1$ ($a \ge 62$).
12. **[Arbitrary-$m$ Universal Cycle Bounds, Sign-Sensitivity & Master Collatz Equivalences](docs/12-arbitrary-cycles-sensitivity-and-master-equivalences.md):** Proves the exact **Arbitrary-$m$ Cycle Sandwich**, an **unconditional** arbitrary-$m$ cycle length bound ($K \ge 94, S \ge 149$, $\ge 243$ standard steps), an Eliahou-type arbitrary-$m$ bound ($K \ge 301{,}739, S \ge 478{,}245$, $\ge 779{,}984$ standard steps under floor $1.085 \times 10^{12}$), exact Böhm–Sontacchi/Lagarias divisibility, a machine-verified **Sign & Constant Sensitivity Barrier** (`3n - 1` and `3n + 5` positive cycles), and the **Four-Way Master Collatz Equivalence Theorem**.
13. **[Proof-Carrying 192-Bit Binary Exponentiation, Hercher's 186-Billion-Step Record & Global $m \le 77 / m \le 82$](docs/13-certified-exponentiation-and-record-cycle-exclusions.md):** Invents a 6ms zero-axiom linear proof-carrying 192-bit binary-exponentiation trace verifier up to $q \sim 10^{22}$, proves the **Exact $K$-Cancellation Lemma**, machine-verifies **Hercher's (2023) exact `186,265,759,595`-step arbitrary-$m$ world record** ($K \ge 72{,}057{,}431{,}991, S \ge 114{,}208{,}327{,}604$) under $2^{68}$, and via a 5-step certified semi-convergent ladder proves **global non-existence of ALL $1 \le m \le 77$ cycles** under $2^{68}$ + LMN 1995 (beating Simons–de Weger 2005's $m \le 68$ by nine full orders!) and **$1 \le m \le 82$** under $2^{71}$ + LMN 1995.
14. **[Near-Optimal Korec Contraction ($\theta = 0.793$), All-Orders $3$-Adic Fiber Vanishing & Tao Cascade](docs/14-sharp-korec-3adic-fiber-vanishing-and-tao-cascade.md):** Sharpens pure-$\mathbb{N}$ Korec density-one contraction to **$\theta = 793/1000 = 0.793$** (within $0.000519$ of the theoretical single-stage $2$-adic limit $\log_4 3$), proves exact all-orders $3$-adic Fourier fiber-sum vanishing and $k$-step renewal unrolling in $\mathbb{Z}[\omega]$, and proves the **Multi-Stage Sub-Polynomial Contraction Cascade** ($n^{0.1}, n^{0.01}, n^{0.001}$) plus the formal `PushforwardSkewBound` bridge to Tao (2019/2022).
15. **[Complete Classification of $\omega(3^s) \le 3$, $> 63.09\%$ Divergent Density & Ultra-Deep Repunit Collapse](docs/15-omega-four-divergent-density-and-ultra-deep-repunits.md):** Proves via a 6-line LTE + mod-$3$ + difference-of-squares argument that **$\omega(3^s) \ge 4$ for ALL $s \ge 5$** ($\omega(3^s) \le 3 \iff s \in \{0, 1, 2, 4\}$), sharpens the divergent odd-step floor to **$> 63.09\%$** (within $0.00003$ of $\log_3 2$) with the exact Dual-Shadow Divergence Dichotomy, and verifies simultaneous post-peak repunit collapses up to $N = 255$ (**$> 2.24 \times 10^{12}\times$** for $u=1$, **$> 5.70 \times 10^{24}\times$** for $u=3$, **$> 1.07 \times 10^{19}\times$** for $u=5$).
16. **[Arbitrary-$m$ Cycle Denominator Arithmetic, Gersonides's Twin, Mod-24 Lock & 21.69-Billion-Digit Threshold](docs/16-cycle-denominator-arithmetic-mod24-and-21billion-digits.md):** Proves Gersonides's twin ($2^S = 3^K + 1 \iff (0,1),(1,2)$), universal odd & $3$-coprime `trajShift` laws, universal $3 \nmid x$ on ANY arbitrary-$m$ cycle, the exact **Mod-24 cycle denominator lock** ($D \bmod 24 \in \{5, 7, 13, 23\}$), and the **21.69-billion-decimal-digit denominator lower bound** $2^{72{,}057{,}431{,}991} < 2^S - 3^K$ under $2^{68}$ + LMN 1995.
17. **[Stern–Brocot $SL_2(\mathbb{Z})$ Tree, Universal Christoffel Coprimality & Unbounded-$m$ Extremality](docs/17-stern-brocot-christoffel-and-extremality.md):** Proves the **Stern–Brocot $2,3$-Smooth Determinant Law** ($B(u)D(v) - B(v)D(u) = 2^\alpha 3^\beta$), **Universal Christoffel Coprimality** ($\gcd(|2^S - 3^K|, B(\sigma^r w_{\mathrm{Chr}})) = 1$), **100% unconditional unbounded-$m$ non-existence** of ALL balanced/Christoffel cycles AND ALL pure $m = K$ ($S \ge 2K$) cycles (ZERO Baker/LMN, ZERO Barina!), a 5-line integer proof of Halbeisen–Hungerbühler extremality, the exact doubling identity $B_{\mathrm{ceil}} + 3^{K-1} = 2 B_{\mathrm{floor}}$, strict envelope $(2^S - 3^K) t_{\min} < B_{\mathrm{floor}}$, and **Universal 2-Fold Dynamic Range** $2K t_{\min} < (K + 1) x_{\max}$.
18. **[Stern–Brocot Renormalization: Generalized Steiner 2-Block Non-Existence ($u^a v^b$) & $r$-Block Exclusions up to $r \le 4{,}000$](docs/18-stern-brocot-renormalization.md):** Lifts Steiner (1977) and Simons–de Weger (2005) to **every depth of the infinite Stern–Brocot tree**: proves unconditional exclusion of all same-sign 2-block words $u^a v^b$, exclusion of **ALL straddling Stern–Brocot 2-block words $u^a v^b$ across the entire infinite tree under LMN 1995 ALONE** (arbitrary unbounded $m$, ZERO Barina!), universal fixed-$r$ finiteness at every depth, and concrete unbounded-$m$ exclusions over $\{u, v\}$ up to **$r \le 187$** (`(2,3),(1,2)`), **$r \le 170$** (`(2,3),(3,5)`), **$r \le 990$** (`(7,11),(5,8)`), and **$r \le 4{,}000$** (`(12,19),(5,8)`)!
19. **[Zero-Loss Convergent Minimum Lemma, Exact $s$-Arc Shell Partitions & World-Record Global $1 \le m \le 91$](docs/19-world-record-m91-and-arc-partitions.md):** Proves the 4-line pure-$\mathbb{N}$ **Zero-Loss Convergent Minimum Lemma**, exact 3-line integer $s$-arc convexity, and 2-level $s$-arc shell partitions advancing our global Lean 4 record to **$1 \le m \le 88$ under Barina 2021 ($2^{68}$)** and **$1 \le m \le 91$ under Barina 2025 ($2^{71}$) — matching Hercher's (2023) published world record** directly inside Lean 4's kernel — plus the formal **$m = 92$ polytope ceiling witness** at $(q_{43}, p_{43})$!
20. **[Cycle Matrix $M_w \mathbf{x} = \mathbf{1}$, Cyclic Cokernel / Smith Normal Form, Exact $\mathbb{F}_p$ Laws & Explicit ABC Barriers](docs/20-matrix-lattice-modular-and-abc-barriers.md):** Formalizes the exact Syracuse cycle matrix balance & $r$-window equations, cyclic cokernel / SNF $\mathrm{diag}(1, \dots, 1, D)$ invariance, universal mod-$p$ phase-sum congruences with exact unconditional **Mod-5** ($\sum 2^{a_j + j} \equiv 0 \pmod 5$) and **Mod-7** ($\sum 5^j 2^{a_j} \equiv 0 \pmod 7$) cycle invariants, Baker-free `ExplicitABC_10` separation & 2-block finiteness, AND the formal **Squarefree ABC Non-Obstruction Barrier** proving why `ExplicitABC_10` alone cannot rule out arbitrary unbounded-$m$ cycles near convergents of $\log_2 3$.
21. **[The Iterated 2-Adic Double-Step Tower & World-Record Global Non-Existence of ALL $1 \le m \le 93$ Cycles](docs/21-iterated-double-step-tower-and-world-record-m93.md):** Invents and kernel-verifies the **Iterated 2-Adic Double-Step Tower** (`DoubleStepClearance` at $B = 76$ and $B = 118$, $9{,}755$ total 3-run classes, $540{,}958$ phase steps proved via pure-kernel `rfl` with zero `native_decide`), compressing two consecutive phases into a single factor of $\log_2 3$ (cutting the cycle height amplification rate in half to $\sqrt{\log_2 3} \approx 1.25895$ per phase!). Breaks directly through Monograph 19's $m = 92$ single-step ceiling and **surpasses Hercher's (2023) peer-reviewed published record $1 \le m \le 91$ by $+2$** to prove **$1 \le m \le 93$** under $2^{71}$ + LMN 1995 inside Lean 4's pure zero-Mathlib kernel (and **$1 \le m \le 90$** under $2^{68}$, **$1 \le m \le 92$** from $B = 76$ alone, plus a parameterized 5-level **$1 \le m \le 96$** theorem whose $161{,}740$ extra 3-run classes at $B \in \{184, 289, 455\}$ pass with 0 failures in zero-dependency Python), alongside the exact $\sqrt{\log_2 3}$ exponential unbounded-$m$ horizon and scholarly comparison to the 2026 preprint frontier.
22. **[2-Interval Exchange Rigidity, Exact Stern–Brocot Parent Determinants & Global Unbounded-$m$ Exclusion of 1-Swap and 2-Billion-Step Localized Christoffel Cycles](docs/22-interval-exchange-rigidity-and-localized-christoffel-exclusions.md):** Attacks **arbitrary unbounded $m \ge 1$** exact divisibility $(2^S - 3^K) \mid B_S(w)$ from interval-exchange geometry and Stern–Brocot $SL_2(\mathbb{Z})$ algebra: proves **100% unconditionally (ZERO LMN, ZERO Barina!)** that every non-trivial cycle has dynamic range **$x_{\max} \ge 2 t_{\min} + 3$** (sharp against the $298{,}679/148{,}813 \approx 2.00708$ rational cycle and piercing Monograph 12's `3n - 1` / `3n + 5` sensitivity barrier), proves the **Exact Stern–Brocot Parent Determinant Laws** ($B(u)D(v) - B(v)D(u) = 2^{S_v - 1} 3^{K_u - 1}$) and universal oddness + collapse of ANY contiguous $W$-window perturbation around `chrPositions K S`, proves **ZERO-Barina global non-existence of ALL 1-swap Almost-Christoffel cycles** (under two-sided LMN 1995 alone, arbitrary unbounded $m$), proves **Universal Stern–Brocot Parent Depth** ($K_u \ge 12.77\text{B}, K_v \ge 6.58\text{B}, \min(S_u, S_v) \ge 10.43\text{B}$ under $2^{68}$ alone — zero LMN!), and proves **2-Billion-Step Localized Christoffel Exclusion** ruling out all contiguous perturbations of width $W \le 2{,}000{,}000{,}000$ ($> 2^{3.17 \times 10^9}$ unstructured bit patterns per coprime $(K, S)$)!
23. **[Symbolic-Dynamical Complexity, Global Delocalization, Dynamic-Range Separation & Universal Rotated Stern–Brocot Determinants](docs/23-symbolic-complexity-and-global-delocalization.md):** Smashes Monograph 22's locality, coprimality, two-sided-LMN, and $+3$ barriers simultaneously across **arbitrary unbounded $m \ge 1$** using combinatorics on words, 2-adic/3-adic binary & Syracuse collision rigidity, and central-word rotation algebra: proves the **Universal Binary Collision Law** ($2^L(T^L b - T^L a) = 3^R(b - a)$) and **Critical Factor-Complexity Barrier $\alpha_* = \frac{\ln 3}{\ln(3/2)} \approx 2.709511$**, ruling out under Barina $2^{68}$ + **one-sided LMN ONLY (NO $\gcd(K,S)=1$!)** ALL binary words with $p_w(L) \le \frac{27}{10} L + 200{,}000{,}000$ (**ALL 2-IETs, 3-IETs, Sturmian, Arnoux–Rauzy, Rote, Period-Doubling, Chacon & 1-circuits $u^a v^b$**) and ALL periodic subwords $u^a$ with overlap $\ge \frac{3}{8} S$; proves **Macroscopic Christoffel Delocalization** ($W > \frac{4}{7} K > 41.17\text{B}$ steps, plus $t_{\min}$-arc $L = O(\log^2 K)$ and $40{,}000 L < K$); breaks locality completely via **Global Unlocalized Syracuse Hamming Delocalization** ($d_{\mathrm{Ham}} > 300{,}000$, asymptotically $\Omega(\sqrt{K})$); smashes Theorem 22.1's $+3$ barrier by $> 10^6\times$ to prove **$x_{\max} > 2 t_{\min} + 8{,}000{,}000$** ($\Omega(K/\log^2 K)$ excess); and proves **100% unconditionally** the **Exact Universal Rotated Stern–Brocot Determinant Identities** for **BOTH** parents $u$ and $v$ across ALL $0 \le t < K$ plus **Universal Rotated Christoffel Coprimality**!
24. **[Height-Slice Local-Scale Complexity, Multi-Valley Amplification, the Complexity–Discrepancy Uncertainty Principle & Unbounded-Alphabet Syracuse Complexity](docs/24-height-slice-local-complexity-and-uncertainty-principle.md):** Extends Monograph 23's unbounded-$m$ collision engine to **every microscopic length scale**, **multi-valley cycles**, **ALL $k$-IETs & polynomial-complexity words $p_w(L) \le C L^d$**, and **unbounded-alphabet Syracuse exponent words**: proves **100% unconditionally** the **Height-Slice Local Complexity Law** ($113 \cdot p_w(L) > 306 H$), ruling out $p_w(L) \le 2 L$ at EVERY microscopic scale $L \ge 164{,}416$ ($0.00014\%$ of $S$!) and $p_w(L) \le 2.70 L$ at EVERY scale $L \ge 14{,}016{,}464$ ($0.0123\%$ of $S$!); proves **Multi-Valley Amplification** ($113 \cdot p_w(L) > 306 V (H - H_0)$), shattering the single-valley $\alpha_* \approx 2.7095$ wall by a factor of $V$ and ruling out **ALL 4-IETs, 5-IETs, and 6-IETs with $\ge 2$ deep valleys**; proves the **Universal Complexity–Discrepancy Uncertainty Principle** ($p_w(L) < S \implies 2^L < 2^{\Delta + 2}(t_{\min} + K)$), forcing $\Delta > 38.06\text{B}$ ($> 90.3\%$ of $S - K$) for ANY 4-IET, $\Delta > 1.15\text{B}$ for ANY 100-IET, and $\Delta > 296\text{k}$ ($\Omega(\sqrt{K})$) plus $M_{\mathrm{all}} > 2^{337{,}947} > 10^{101{,}732}$ (zero LMN!) for ANY quadratic-complexity cycle $p_w(L) \le L^2$; and proves the **Unbounded-Alphabet Syracuse Local Complexity Law** (slope $3667/1356 \approx 2.70428 > 2.70$, ruling out $p_{\mathrm{Syr}}(R) \le 2.70 R$ at every scale $R \ge 16.44\text{M}$ and $2.70 R + 100\text{M}$ globally)!
25. **[Global Bivariate & $(p, q)$-adic Diophantine Equations Beyond Collatz](docs/25-global-bivariate-diophantine-equations.md):** Lifts the entire algebraic machinery **100% unconditionally** (ZERO LMN, ZERO Barina!) to arbitrary bivariate integers $(X, Y) \in \mathbb{Z}^2$ and arbitrary coprime bases $(p, q)$: proves the **Exact Bivariate Stern–Brocot Determinant** ($B_u D_v - B_v D_u = (X - 1) X^{S_v - 1} Y^{K_u - 1}$) and universal rotated determinants for BOTH parents $u, v$; proves **Universal $(p, q)$-Christoffel GCD $\mid (p - 1)$**, **Universal $(2, q)$ Coprimality** across all odd $q \ge 3$ ($3n+1, 5n+1, 7n+1, \dots$), and **COMPLETE GLOBAL NON-EXISTENCE** of positive $(2, q)$-Christoffel solutions for ALL $q \equiv 1 \pmod 4$; proves **COMPLETE GLOBAL SOLUTIONS** of even-exponent Catalan–Pillai equations ($2^S + 1 = q^{2m} \iff (3, 1, 3)$; $2^S - 1 = q^{2m}$ has 0 solutions) and **UNIQUE** negative even-step $(2, q)$-Christoffel solution $(q, m, S) = (3, 1, 3)$; proves **Universal $(p, q)$-adic $W$-Window Non-Vanishing** ($p \nmid \Omega_{p,q}$); and proves the **Universal $(p, q)$-Affine Collision Identity, Growth/Decay Bounds & Critical Slope $\alpha_*(p, q) = \frac{\ln q}{\ln(q/p)} \sim p \ln p \to \infty$**!
26. **[Divergent-Orbit Symbolic Complexity, Exact 2-Adic Return-Defect & Cycle Moment / Mass-Concentration Laws](docs/26-divergent-complexity-and-cycle-moments.md):** Attacks **both** halves of the open Collatz Conjecture **100% unconditionally** (ZERO LMN, ZERO Barina!): proves **Eventual Itinerary Periodicity Forces a Cycle** (no divergent orbit can have an eventually periodic parity sequence); proves the **Universal Divergent-Orbit Complexity Floor** $\alpha_{\mathrm{div}}(p, q) = \frac{\ln p}{\ln(q/p)} = \alpha_{\mathrm{cycle}}(p, q) - 1$ and concrete Collatz $3^{17} < 2^{27}$ bound $p_w(10m + L_0) \ge 17m$ (slope $\ge 1.70$, unconditionally ruling out ALL Sturmian, 2-IET, Fibonacci & Period-Doubling divergent orbits!); proves the **Exact $2$-Adic Return-Defect Identity** $2^N (x_N - x_0) = B_N - (2^N - 3^{K_N}) x_0$ with exact descent/cycle criteria; and proves the **Exact $d$-th Moment Cycle Balance Hierarchy** (explicit $d = 1, 2$ balance laws) and the **Two-Tier Mass-Concentration Inequality** $2^S t_{\min}^{K_{\mathrm{low}}} M^{K_{\mathrm{high}}} \le (3 t_{\min} + 1)^{K_{\mathrm{low}}} (3 M + 1)^{K_{\mathrm{high}}}$!
27. **[Divergent-Orbit Growth–Complexity Uncertainty, Universal $(p, q)$-Adic Injectivity, Mod-12 Cycle Transition Laws & High-Altitude Compression](docs/27-growth-complexity-uncertainty-and-mod12-cycles.md):** Proves **100% unconditionally** (ZERO LMN, ZERO Barina!) the **Divergent-Orbit Growth–Complexity Uncertainty Principle** ($p_w(L) < N \implies \exists s < N,\, T^s(x_0) \ge p^L$, proving **no sub-exponential divergent orbit can have linear complexity** and **no polynomial-growth divergent orbit can have polynomial complexity**); proves **Universal $(p, q)$-Adic Itinerary Injectivity** on $\{0, \dots, p^N - 1\}$; proves the **Exact Mod-3 Parity Bijection**, **Mod-4 Exponent Dichotomy**, and **Mod-12 Forbidden Transitions** ($\{7, 11\} \not\to \{1, 7\} \pmod{12}$) on every odd Syracuse cycle; and proves the **Exact High-Altitude Cycle Compression Law** compressing every pair of elements $\ge 3 t_{\min}$ strictly below a single $t_{\min}$ factor times $3$!
28. **[Unconditional Barriers Against Fast-Growing Divergent Orbits](docs/28-fast-growing-divergent-orbit-barriers.md):** Directly targets the **fast-growing divergent orbit** frontier **100% unconditionally** (ZERO LMN, ZERO Barina!): proves the **Universal Odd-Run Ceiling** ($2^{r+t} \le 3^t(x_0 + 1)$, forcing an even step whenever $3^t(x_0 + 1) < 2^{r+t}$ and $\Omega(\log N)$ even steps in every orbit); proves the **Floor-Bounded Multiplicative Fast-Growth Inequality** ($2^N M^{K(N)} x_N \le (3M + 1)^{K(N)} x_0$, forcing odd-step density $K(N)/N \ge \frac{1 + \gamma}{\log_2 3}$); proves the **Universal Exact $2$-Adic Chernoff Exponential Extinction Law** ($c^{K_0} \cdot |\{x < 2^N : K(x, N) \ge K_0\}| \le (1 + c)^N$, crushing $\rho = 9/10$ orbits by $> 39\times$ per 10 steps); and proves **unconditional exclusion of ALL uniformly fast-growing ($\le 1$ even step per length-$L$ window) divergent orbits** (forcing $\ge 2$ even steps inside some length-$L$ window of $[0, 17m)$)!

---

## Theorem Index

Every theorem below has a complete mathematical proof in `docs/`, an automated computational test in [`tests/test_theorems.py`](tests/test_theorems.py), and a **zero-`sorry`, zero-custom-axiom Lean 4 formalization** audited in [`lean/CollatzResearch/AxiomAudit.lean`](lean/CollatzResearch/AxiomAudit.lean) (**248 audited theorems**).

| ID | Theorem | Monograph | Lean 4 Verification |
|---|---|---|---|
| **1.1** | Lattice Coverage & Canonical Representation ($g(x, -y) = 2^x(y+1) - 1$) | [`01-lattice-perspective.md`](docs/01-lattice-perspective.md) | [`Doc01Lattice.lean`](lean/CollatzResearch/Doc01Lattice.lean) |
| **1.2** | Lattice Step Law ($T(g(x, -y)) = g(x - 1, -(3y + 2))$) | [`01-lattice-perspective.md`](docs/01-lattice-perspective.md) | [`Doc01Lattice.lean`](lean/CollatzResearch/Doc01Lattice.lean) |
| **1.3** | Iterated Lattice Collapse ($H(x, -y) = 3^x(y + 1) - 1$ in $2x$ steps) | [`01-lattice-perspective.md`](docs/01-lattice-perspective.md) | [`Doc01Lattice.lean`](lean/CollatzResearch/Doc01Lattice.lean) |
| **2.1–2.3** | Isolated $3G$ Expansion, First-Order Carry & Second-Order Collision | [`02-binary-carry-algebra.md`](docs/02-binary-carry-algebra.md) | [`Doc02BinaryAlgebra.lean`](lean/CollatzResearch/Doc02BinaryAlgebra.lean) |
| **3.1** | Right-$k$ Countdown ($\mathrm{rk}(x) = k \ge 2 \Rightarrow \nu_2 = 1,\; \mathrm{rk}(C(x)) = k - 1$) | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) | [`Doc03StructuralDynamics.lean`](lean/CollatzResearch/Doc03StructuralDynamics.lean) |
| **3.2–3.4** | Alternating Annihilation, $\mathrm{rk}=1$ Division Law & Repunit First Step | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) | [`Doc03StructuralDynamics.lean`](lean/CollatzResearch/Doc03StructuralDynamics.lean) |
| **3.5** | Equivalence of Collatz to Repunit Reachability & Strict Descent | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) | [`Doc03StructuralDynamics.lean`](lean/CollatzResearch/Doc03StructuralDynamics.lean) |
| **3.6** | Repunit Odd–Even Pairing ($C^{(k+1)}(2^k-1) = C^{(k+1)}(2^{k+1}-1)$ for odd $k \ge 3$) | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) | [`Doc03StructuralDynamics.lean`](lean/CollatzResearch/Doc03StructuralDynamics.lean) |
| **3.7** | Exact All-Singleton Preimage Characterization of Repunits | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) | [`Doc03StructuralDynamics.lean`](lean/CollatzResearch/Doc03StructuralDynamics.lean) |
| **3.8** | Complete $2$-Adic Alternation of $\mathrm{rk}(3^s(2^k - 1))$ via LTE | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) | [`Doc03StructuralDynamics.lean`](lean/CollatzResearch/Doc03StructuralDynamics.lean) |
| **4.1–4.2** | Unshifted Collatz Recurrence & Multi-Block Additive Decomposition | [`04-decomposition-and-popcount.md`](docs/04-decomposition-and-popcount.md) | [`Doc04Decomposition.lean`](lean/CollatzResearch/Doc04Decomposition.lean) |
| **4.3–4.4** | Isolated Trailing-Zero Countdown & Inter-Block Collision Timing Law | [`04-decomposition-and-popcount.md`](docs/04-decomposition-and-popcount.md) | [`Doc04Decomposition.lean`](lean/CollatzResearch/Doc04Decomposition.lean) |
| **4.5** | Exact Countdown Popcount ($\omega(C^{(s)}(2^k-1)) = \omega(3^s) + k - s - 1$) | [`04-decomposition-and-popcount.md`](docs/04-decomposition-and-popcount.md) | [`Doc04Decomposition.lean`](lean/CollatzResearch/Doc04Decomposition.lean) |
| **5.1–5.2** | Repunit Decay ($2k$ steps to $3^k - 1$) & Implicit $2$-Adic Diophantine Encoding | [`05-base-agnostic-wave-model.md`](docs/05-base-agnostic-wave-model.md) | [`Doc05WaveModel.lean`](lean/CollatzResearch/Doc05WaveModel.lean) |
| **5.3** | Isolated Window Period ($2^{l-2}$) & Exact $\bmod 8$ Density ($\rho(l) = \frac{1}{2} + \frac{1}{l}$) | [`05-base-agnostic-wave-model.md`](docs/05-base-agnostic-wave-model.md) | [`Doc05WaveModel.lean`](lean/CollatzResearch/Doc05WaveModel.lean) |
| **5.4** | Linear Carry Superposition & Continuous $\mathrm{rk}$ Carry Annihilation | [`05-base-agnostic-wave-model.md`](docs/05-base-agnostic-wave-model.md) | [`Doc05WaveModel.lean`](lean/CollatzResearch/Doc05WaveModel.lean) |
| **6.1** | Lattice Phase Map $P(t)$, Affine Law & $(2,3)$-Adic Valuation Conservation | [`06-lattice-phase-ergodicity-and-tao-duality.md`](docs/06-lattice-phase-ergodicity-and-tao-duality.md) | [`Doc06LatticePhaseErgodicity.lean`](lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean) |
| **6.2** | Exact Parity Vector Bijection $\Phi_N : \mathbb{Z}/2^N\mathbb{Z} \xrightarrow{\sim} \{0,1\}^N$ | [`06-lattice-phase-ergodicity-and-tao-duality.md`](docs/06-lattice-phase-ergodicity-and-tao-duality.md) | [`Doc06LatticePhaseErgodicity.lean`](lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean) |
| **6.3–6.5** | Pure-$\mathbb{N}$ Markov Decay, Terras (1976) & Korec (1994, $\theta = 4/5$) Density-One | [`06-lattice-phase-ergodicity-and-tao-duality.md`](docs/06-lattice-phase-ergodicity-and-tao-duality.md) | [`Doc06LatticePhaseErgodicity.lean`](lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean) |
| **6.6** | Operator-Algebraic Half-Shift Duality ($\Psi \stackrel{d}{=} 2^{-1}\Gamma$, Tao $3$-Adic Bridge) | [`06-lattice-phase-ergodicity-and-tao-duality.md`](docs/06-lattice-phase-ergodicity-and-tao-duality.md) | [`Doc06LatticePhaseErgodicity.lean`](lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean) |
| **7.1** | Exact Dual Lattice $m$-Cycle Equation (Arbitrary $m \ge 1$; $\mathbb{Z}^+ / \mathbb{Z}^-$ Symmetry) | [`07-dual-lattice-cycles-and-steiner-bounds.md`](docs/07-dual-lattice-cycles-and-steiner-bounds.md) | [`Doc07DualLatticeCycles.lean`](lean/CollatzResearch/Doc07DualLatticeCycles.lean) |
| **7.2** | Baker-Free Cycle Exclusions (Multiples of $3$; Repunit 1- & 2-Cycles) | [`07-dual-lattice-cycles-and-steiner-bounds.md`](docs/07-dual-lattice-cycles-and-steiner-bounds.md) | [`Doc07DualLatticeCycles.lean`](lean/CollatzResearch/Doc07DualLatticeCycles.lean) |
| **7.3–7.4** | Convergent-Determinant 1-Cycle Exclusion ($2 \le k \le 15600$) & Steiner (1977) Global 1-Cycle Theorem | [`07-dual-lattice-cycles-and-steiner-bounds.md`](docs/07-dual-lattice-cycles-and-steiner-bounds.md) | [`Doc07DualLatticeCycles.lean`](lean/CollatzResearch/Doc07DualLatticeCycles.lean) |
| **7.5** | Exact Lattice $m$-Cycle Phase Height Bounds | [`07-dual-lattice-cycles-and-steiner-bounds.md`](docs/07-dual-lattice-cycles-and-steiner-bounds.md) | [`Doc07DualLatticeCycles.lean`](lean/CollatzResearch/Doc07DualLatticeCycles.lean) |
| **8.1** | Post-Decay Quadratic Recurrence $X_{a+1} = X_a + 2^{a+1}X_a^2 \to \frac{u}{4}\log_2(3)$ & Mod-16 Lock | [`08-2adic-log-stabilization-omega-and-barriers.md`](docs/08-2adic-log-stabilization-omega-and-barriers.md) | [`Doc08TwoAdicStabilizationAndBarriers.lean`](lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean) |
| **8.2** | Gersonides (1343) & Elementary $\omega(3^s)$ Lower Bounds ($\ge 3$ for $s \ge 3$, $\ge 4$ for odd $s \ge 3$) | [`08-2adic-log-stabilization-omega-and-barriers.md`](docs/08-2adic-log-stabilization-omega-and-barriers.md) | [`Doc08TwoAdicStabilizationAndBarriers.lean`](lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean) |
| **8.3** | Divergent-Orbit Dual $3\Delta - 1$ Recurrence, Strict $\Delta_N > 1$ Barrier & Peak Amplification | [`08-2adic-log-stabilization-omega-and-barriers.md`](docs/08-2adic-log-stabilization-omega-and-barriers.md) | [`Doc08TwoAdicStabilizationAndBarriers.lean`](lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean) |
| **9.1** | Universal Exponential Height Theorem for Arbitrary $m$-Cycles ($2^{p^{m-1}K} \le (t_0+1)^{D_m(p,q)}$) | [`09-universal-m-cycle-bounds-and-global-exclusions.md`](docs/09-universal-m-cycle-bounds-and-global-exclusions.md) | [`Doc09HigherMCycles.lean`](lean/CollatzResearch/Doc09HigherMCycles.lean) |
| **9.2** | Exact $m$-Cycle Product Bound, Farey-Mediant Exclusion & Universal Fixed-$m$ Finiteness ($K < 2^{3m+45}$) | [`09-universal-m-cycle-bounds-and-global-exclusions.md`](docs/09-universal-m-cycle-bounds-and-global-exclusions.md) | [`Doc09HigherMCycles.lean`](lean/CollatzResearch/Doc09HigherMCycles.lean) |
| **9.3–9.4** | Unconditional $t_{\min} > 6000$, $K \ge 301{,}739$ & Global Non-Existence of ALL $1$- to $6$-Cycles | [`09-universal-m-cycle-bounds-and-global-exclusions.md`](docs/09-universal-m-cycle-bounds-and-global-exclusions.md) | [`Doc09HigherMCycles.lean`](lean/CollatzResearch/Doc09HigherMCycles.lean) |
| **10.1–10.2** | Deterministic $3$-Adic Regeneration/Memory Erasure, $S_1$ Collapse & Pure-$\mathbb{Z}$ Doeblin Spectral Gap | [`10-3adic-spectral-gap-regeneration-and-fourier-decay.md`](docs/10-3adic-spectral-gap-regeneration-and-fourier-decay.md) | [`Doc10ThreeAdicSpectralGap.lean`](lean/CollatzResearch/Doc10ThreeAdicSpectralGap.lean) |
| **10.3** | Exact $3$-Adic LTE for $2$, Eisenstein 3-Fiber Fourier Contraction & Zero-Axiom Mod-9 Measures | [`10-3adic-spectral-gap-regeneration-and-fourier-decay.md`](docs/10-3adic-spectral-gap-regeneration-and-fourier-decay.md) | [`Doc10ThreeAdicSpectralGap.lean`](lean/CollatzResearch/Doc10ThreeAdicSpectralGap.lean) |
| **11.1** | Shadow Lattice Phase Duality ($\Delta_N > 1 + (2/3)^k(2^\ell - 1)$) & Bounded-Shadow Halving Cap | [`11-shadow-phase-duality-divergent-density-and-repunit-descent.md`](docs/11-shadow-phase-duality-divergent-density-and-repunit-descent.md) | [`Doc11ShadowDualityAndRepunitDescent.lean`](lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean) |
| **11.2** | Divergent-Orbit Exact $> 63\%$ Odd-Step Density Floor & Natural Density Zero | [`11-shadow-phase-duality-divergent-density-and-repunit-descent.md`](docs/11-shadow-phase-duality-divergent-density-and-repunit-descent.md) | [`Doc11ShadowDualityAndRepunitDescent.lean`](lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean) |
| **11.3** | Modular Quadratic Lock & Simultaneous $> 134{,}391\times$ Post-Peak Collapse for $2^{2^a} - 1, 2^{2^a - 1} - 1$ | [`11-shadow-phase-duality-divergent-density-and-repunit-descent.md`](docs/11-shadow-phase-duality-divergent-density-and-repunit-descent.md) | [`Doc11ShadowDualityAndRepunitDescent.lean`](lean/CollatzResearch/Doc11ShadowDualityAndRepunitDescent.lean) |
| **12.1** | Universal Arbitrary-$m$ Cycle Bounds ($K \ge 94, S \ge 149$ Unconditional; $K \ge 301{,}739, S \ge 478{,}245$ Under Floor) | [`12-arbitrary-cycles-sensitivity-and-master-equivalences.md`](docs/12-arbitrary-cycles-sensitivity-and-master-equivalences.md) | [`Doc12ArbitraryCyclesAndEquivalences.lean`](lean/CollatzResearch/Doc12ArbitraryCyclesAndEquivalences.lean) |
| **12.2–12.3** | Periodic-Orbit Divisibility, Sign/Constant Sensitivity Barrier & Four-Way Master Collatz Equivalence | [`12-arbitrary-cycles-sensitivity-and-master-equivalences.md`](docs/12-arbitrary-cycles-sensitivity-and-master-equivalences.md) | [`Doc12ArbitraryCyclesAndEquivalences.lean`](lean/CollatzResearch/Doc12ArbitraryCyclesAndEquivalences.lean) |
| **13.1** | Proof-Carrying 192-Bit Binary-Exponentiation Trace Verifier (up to $q \sim 10^{22}$ in ~6 ms) | [`13-certified-exponentiation-and-record-cycle-exclusions.md`](docs/13-certified-exponentiation-and-record-cycle-exclusions.md) | [`Doc13CertifiedExpAndRecordCycles.lean`](lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean) |
| **13.2–13.3** | Exact $K$-Cancellation, **Hercher (2023) `186.26B`-Step Record** & **Global $1 \le m \le 77$ ($2^{68}$) / $m \le 82$ ($2^{71}$)** | [`13-certified-exponentiation-and-record-cycle-exclusions.md`](docs/13-certified-exponentiation-and-record-cycle-exclusions.md) | [`Doc13CertifiedExpAndRecordCycles.lean`](lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean) |
| **14.1** | Near-Optimal Korec Contraction **$\theta = 793/1000 = 0.793$** (within $0.000519$ of $\log_4 3$) & Exponential Decay | [`14-sharp-korec-3adic-fiber-vanishing-and-tao-cascade.md`](docs/14-sharp-korec-3adic-fiber-vanishing-and-tao-cascade.md) | [`Doc14SharpKorecAndTaoCascade.lean`](lean/CollatzResearch/Doc14SharpKorecAndTaoCascade.lean) |
| **14.2–14.3** | All-Orders $3$-Adic Fiber Vanishing, Renewal Unrolling & Multi-Stage Sub-Polynomial Tao Cascade Bridge | [`14-sharp-korec-3adic-fiber-vanishing-and-tao-cascade.md`](docs/14-sharp-korec-3adic-fiber-vanishing-and-tao-cascade.md) | [`Doc14SharpKorecAndTaoCascade.lean`](lean/CollatzResearch/Doc14SharpKorecAndTaoCascade.lean) |
| **15.1–15.2** | **Complete $\omega(3^s) \le 3$ Classification ($\omega(3^s) \ge 4$ for $s \ge 5$)**, **$> 63.09\%$ Floor** & Dual-Shadow Dichotomy | [`15-omega-four-divergent-density-and-ultra-deep-repunits.md`](docs/15-omega-four-divergent-density-and-ultra-deep-repunits.md) | [`Doc15OmegaFourDivergentAndDeepRepunits.lean`](lean/CollatzResearch/Doc15OmegaFourDivergentAndDeepRepunits.lean) |
| **15.3** | Ultra-Deep Universal $2$-Adic Repunit Collapse up to $N = 255$ (**$> 2.24 \times 10^{12}\times$** to **$> 5.70 \times 10^{24}\times$**) | [`15-omega-four-divergent-density-and-ultra-deep-repunits.md`](docs/15-omega-four-divergent-density-and-ultra-deep-repunits.md) | [`Doc15OmegaFourDivergentAndDeepRepunits.lean`](lean/CollatzResearch/Doc15OmegaFourDivergentAndDeepRepunits.lean) |
| **16.1–16.3** | Gersonides Twin, Universal $3 \nmid x$ on Cycles, **Mod-24 Denom Lock** & **21.69B-Digit Denominator Threshold** | [`16-cycle-denominator-arithmetic-mod24-and-21billion-digits.md`](docs/16-cycle-denominator-arithmetic-mod24-and-21billion-digits.md) | [`Doc16CycleArithmeticAndDivisibility.lean`](lean/CollatzResearch/Doc16CycleArithmeticAndDivisibility.lean) |
| **17.1–17.3** | **Stern–Brocot $SL_2(\mathbb{Z})$ Det Law**, **Universal Christoffel Coprimality**, **Unconditional No Balanced / Pure $m = K$ Cycles (Unbounded $m$)**, Halbeisen–Hungerbühler Extremality & **2-Fold Dynamic Range** | [`17-stern-brocot-christoffel-and-extremality.md`](docs/17-stern-brocot-christoffel-and-extremality.md) | [`Doc17SternBrocotChristoffel.lean`](lean/CollatzResearch/Doc17SternBrocotChristoffel.lean) |
| **18.1–18.3** | **Generalized Steiner 2-Block Non-Existence ($u^a v^b$, Unbounded $m$, ZERO Barina!)** & **Stern–Brocot Renormalized $r$-Block Exclusions up to $r \le 4{,}000$** | [`18-stern-brocot-renormalization.md`](docs/18-stern-brocot-renormalization.md) | [`Doc18SternBrocotRenormalization.lean`](lean/CollatzResearch/Doc18SternBrocotRenormalization.lean) |
| **19.1–19.3** | **Zero-Loss Convergent Minimum Lemma**, **Exact $s$-Arc Shell Partitions**, **Global $1 \le m \le 88$ ($2^{68}$) & WORLD RECORD MATCH $1 \le m \le 91$ ($2^{71}$)** & **$m = 92$ Polytope Ceiling Witness** | [`19-world-record-m91-and-arc-partitions.md`](docs/19-world-record-m91-and-arc-partitions.md) | [`Doc19WorldRecordM91AndArcPartitions.lean`](lean/CollatzResearch/Doc19WorldRecordM91AndArcPartitions.lean) |
| **20.1–20.3** | **Cycle Matrix $M_w \mathbf{x} = \mathbf{1}$ Balance / SNF Cokernel**, **Exact Mod-5 & Mod-7 Phase-Sum Laws**, **Explicit ABC Separation & Squarefree ABC Non-Obstruction Barrier** | [`20-matrix-lattice-modular-and-abc-barriers.md`](docs/20-matrix-lattice-modular-and-abc-barriers.md) | [`Doc20MatrixLatticeAndDivisibilityBarriers.lean`](lean/CollatzResearch/Doc20MatrixLatticeAndDivisibilityBarriers.lean) |
| **21.1–21.3** | **Iterated 2-Adic Double-Step Tower** ($\sqrt{\log_2 3}$ Rate), **Global $1 \le m \le 90$ ($2^{68}$)**, **$1 \le m \le 93$ ($2^{71}$, Pure Zero-Mathlib Lean 4 Kernel!)**, **Parameterized $1 \le m \le 96$** & **Exponential Horizon** | [`21-iterated-double-step-tower-and-world-record-m93.md`](docs/21-iterated-double-step-tower-and-world-record-m93.md) | [`DoubleStepCore.lean`](lean/CollatzResearch/DoubleStepCore.lean), [`Doc21IteratedDoubleStepWorldRecord.lean`](lean/CollatzResearch/Doc21IteratedDoubleStepWorldRecord.lean) |
| **22.1–22.3** | **2-IET Rigidity & Sharp $x_{\max} \ge 2 t_{\min} + 3$ (Unconditional!)**, **Exact Stern–Brocot Parent Dets & $W$-Window Collapse**, **Zero-Barina 1-Swap Exclusion**, **Universal 10.44B-Bit Parent Depth (Zero LMN!)** & **2-Billion-Step Localized Christoffel Exclusion (Unbounded $m$)** | [`22-interval-exchange-rigidity-and-localized-christoffel-exclusions.md`](docs/22-interval-exchange-rigidity-and-localized-christoffel-exclusions.md) | [`Doc22IntervalExchangeAndLocalizedChristoffel.lean`](lean/CollatzResearch/Doc22IntervalExchangeAndLocalizedChristoffel.lean) |
| **23.1–23.5** | **Universal Collision Law & Complexity Exclusion $p_w(L) \le 2.70 L + 200\text{M}$ (ALL 2/3-IETs, Sturmian, Rote, Arnoux–Rauzy, Chacon; Periodic $\ge \frac{3}{8} S$)**, **Macroscopic Christoffel $W > \frac{4}{7} K$ ($> 41.17\text{B}$)**, **Global Hamming $d_{\mathrm{Ham}} > 300\text{k}$ ($\Omega(\sqrt{K})$)**, **$x_{\max} > 2 t_{\min} + 8\text{M}$** & **Exact Rotated Stern–Brocot Dets ($u, v$) + Rotated Coprimality (Unconditional!)** | [`23-symbolic-complexity-and-global-delocalization.md`](docs/23-symbolic-complexity-and-global-delocalization.md) | [`Doc23SymbolicComplexityAndGlobalDelocalization.lean`](lean/CollatzResearch/Doc23SymbolicComplexityAndGlobalDelocalization.lean) |
| **24.1–24.4** | **Height-Slice Local-Scale Complexity ($p_w(L) > 2L$ from $L = 164\text{k}$, $> 2.70L$ from $14\text{M}$)**, **Multi-Valley Amplification (NO 4-, 5-, 6-IET with $\ge 2$ deep valleys!)**, **Complexity–Discrepancy Uncertainty Principle (ALL $k$-IETs & $p_w(L) \le L^2 \implies \Delta > 296\text{k}, M > 10^{101{,}732}$)** & **Unbounded-Alphabet Syracuse Local Complexity** | [`24-height-slice-local-complexity-and-uncertainty-principle.md`](docs/24-height-slice-local-complexity-and-uncertainty-principle.md) | [`Doc24HeightSliceComplexityAndUncertainty.lean`](lean/CollatzResearch/Doc24HeightSliceComplexityAndUncertainty.lean) |
| **25.1–25.5** | **100% Unconditional Global Bivariate & $(p, q)$-adic Diophantine Solutions:** **Exact Bivariate SB Det $(X-1)X^{S_v-1}Y^{K_u-1}$ & Rotated Dets**, **Universal $(p,q)$-Christoffel GCD $\mid (p-1)$ & ZERO Positive Solutions for ALL $q \equiv 1 \pmod 4$**, **Complete Even Catalan–Pillai ($2^S \pm 1 = q^{2m}$) & Unique Negative $(3,1,3)$**, **Universal $(p,q)$-adic $W$-Window Non-Vanishing** & **Universal $(p,q)$-Affine Collision / Critical Slope $\alpha_*(p,q) = \frac{\ln q}{\ln(q/p)}$** | [`25-global-bivariate-diophantine-equations.md`](docs/25-global-bivariate-diophantine-equations.md) | [`Doc25GlobalBivariateDiophantineEquations.lean`](lean/CollatzResearch/Doc25GlobalBivariateDiophantineEquations.lean) |
| **26.1–26.4** | **100% Unconditional Divergent Complexity & Cycle Moments:** **No Eventually Periodic Divergent Orbits**, **Divergent Complexity Floor $\alpha_{\mathrm{div}}(p,q) = \frac{\ln p}{\ln(q/p)} = \alpha_{\mathrm{cycle}} - 1$ ($\ge 1.70 L$ for Collatz, ruling out ALL Sturmian / 2-IET / Period-Doubling)**, **Exact $2$-Adic Return-Defect** & **Exact Cycle Moment Hierarchy + Two-Tier Mass-Concentration Inequality** | [`26-divergent-complexity-and-cycle-moments.md`](docs/26-divergent-complexity-and-cycle-moments.md) | [`Doc26DivergentComplexityAndCycleMoments.lean`](lean/CollatzResearch/Doc26DivergentComplexityAndCycleMoments.lean) |
| **27.1–27.4** | **100% Unconditional Growth–Complexity Uncertainty & Mod-12 Cycle Laws:** **Divergent Growth–Complexity Uncertainty ($p_w(L) < N \implies \max_{s < N} x_s \ge p^L$)**, **Universal $(p, q)$-Adic Itinerary Injectivity**, **Mod-3 / Mod-4 / Mod-12 Forbidden Transitions ($\{7, 11\} \not\to \{1, 7\} \pmod{12}$)** & **Exact High-Altitude Cycle Compression** | [`27-growth-complexity-uncertainty-and-mod12-cycles.md`](docs/27-growth-complexity-uncertainty-and-mod12-cycles.md) | [`Doc27GrowthComplexityUncertaintyAndMod12Cycles.lean`](lean/CollatzResearch/Doc27GrowthComplexityUncertaintyAndMod12Cycles.lean) |
| **28.1–28.4** | **100% Unconditional Fast-Growing Divergent-Orbit Barriers:** **Odd-Run Ceiling $2^{r+t} \le 3^t(x_0+1)$**, **Floor-Bounded Fast-Growth Odd-Density Law**, **Universal $2$-Adic Chernoff Extinction ($c^{K_0} \cdot \mathrm{count} \le (1+c)^N$)** & **Exclusion of Uniformly $\le 1$-Even-Step Divergent Orbits** | [`28-fast-growing-divergent-orbit-barriers.md`](docs/28-fast-growing-divergent-orbit-barriers.md) | [`Doc28FastGrowingDivergentOrbitBarriers.lean`](lean/CollatzResearch/Doc28FastGrowingDivergentOrbitBarriers.lean) |

---

## Repository Structure

```text
.
├── docs/
│   ├── 01-lattice-perspective.md                                      # Formalized 2020 handwritten notes + digitized grid
│   ├── 02-binary-carry-algebra.md                                     # 3x block expansion & bitwise carry synthesis
│   ├── 03-structural-dynamics.md                                      # Core odd-map, repunit, and rk theorems
│   ├── 04-decomposition-and-popcount.md                               # Unshifted decomposition, collisions, ω(3^s) barrier
│   ├── 05-base-agnostic-wave-model.md                                 # Binomial waves, Diophantine encoding & density laws
│   ├── 06-lattice-phase-ergodicity-and-tao-duality.md                 # Lattice Phase Map, Terras/Korec & Tao 3-adic duality
│   ├── 07-dual-lattice-cycles-and-steiner-bounds.md                   # Dual m-cycles, repunit exclusions & Steiner 1-cycles
│   ├── 08-2adic-log-stabilization-omega-and-barriers.md               # 2-adic log_2(3), Gersonides, Δ_N > 1 & updated status
│   ├── 09-universal-m-cycle-bounds-and-global-exclusions.md           # Universal m-cycle height, finiteness & global m <= 6
│   ├── 10-3adic-spectral-gap-regeneration-and-fourier-decay.md        # 3-adic regeneration, Doeblin gap & Eisenstein decay
│   ├── 11-shadow-phase-duality-divergent-density-and-repunit-descent.md # Shadow phase law, >63% density & 134,391x repunit drop
│   ├── 12-arbitrary-cycles-sensitivity-and-master-equivalences.md     # Arbitrary-m bounds, sensitivity barrier & equivalences
│   ├── 13-certified-exponentiation-and-record-cycle-exclusions.md     # 192-bit traces, Hercher 186B record, global m<=77/82
│   ├── 14-sharp-korec-3adic-fiber-vanishing-and-tao-cascade.md        # Korec 0.793, 3-fiber vanishing & Tao cascade bridge
│   ├── 15-omega-four-divergent-density-and-ultra-deep-repunits.md     # ω(3^s)>=4 (s>=5), >63.09% floor & >5.7e24x repunits
│   ├── 16-cycle-denominator-arithmetic-mod24-and-21billion-digits.md  # Gersonides twin, Mod-24 lock & 21.69B-digit denom
│   ├── 17-stern-brocot-christoffel-and-extremality.md                 # Stern-Brocot SL_2(Z), Christoffel coprimality & 2x range
│   ├── 18-stern-brocot-renormalization.md                             # Generalized Steiner u^a v^b & r-block up to r<=4000
│   ├── 19-world-record-m91-and-arc-partitions.md                      # Zero-loss min, s-arc shells, world-record m<=91 & m=92 witness
│   ├── 20-matrix-lattice-modular-and-abc-barriers.md                  # Cycle matrix M*x=1, SNF, mod-5/7 laws & ABC barrier
│   ├── 21-iterated-double-step-tower-and-world-record-m93.md          # Iterated 2-adic Double-Step Tower & m<=93 / m<=96
│   ├── 22-interval-exchange-rigidity-and-localized-christoffel-exclusions.md # 2-IET xMax>=2*tMin+3, Zero-Barina 1-Swap & 2B-Window
│   ├── 23-symbolic-complexity-and-global-delocalization.md            # Complexity <=2.70L+200M, W>(4/7)K, Hamming >300k, xMax>2*tMin+8M & Rotated SB
│   ├── 24-height-slice-local-complexity-and-uncertainty-principle.md  # Microscopic local scale, Multi-Valley 4/5/6-IET, Uncertainty & Syracuse complexity
│   ├── 25-global-bivariate-diophantine-equations.md                   # Global bivariate SB dets, (p,q)-Christoffel GCDs, Catalan-Pillai & (p,q)-affine laws
│   ├── 26-divergent-complexity-and-cycle-moments.md                   # Divergent-orbit complexity >=1.70*L, 2-adic return-defect & cycle moments/mass concentration
│   ├── 27-growth-complexity-uncertainty-and-mod12-cycles.md           # Divergent growth-complexity uncertainty, (p,q)-adic injectivity & mod-12 forbidden transitions
│   ├── 28-fast-growing-divergent-orbit-barriers.md                    # Odd-run ceiling, fast-growth density, 2-adic Chernoff extinction & <=1-even-step exclusion
│   └── scans/                                                         # Original 2020 handwritten PDF scans (archival)
├── lean/                                                              # Pure Lean 4 (42,050 lines, 0 sorry, 0 custom axioms)
│   ├── lean-toolchain
│   ├── lakefile.toml
│   ├── CollatzResearch.lean
│   └── CollatzResearch/
│       ├── Basic.lean                                                 # Core Collatz maps, v2/v3, LTE, popcount, rk
│       ├── Doc01Lattice.lean                                          # Theorems 1.1–1.3
│       ├── Doc02BinaryAlgebra.lean                                    # Theorems 2.1–2.3
│       ├── Doc03StructuralDynamics.lean                               # Theorems 3.1–3.8
│       ├── Doc04Decomposition.lean                                    # Theorems 4.1–4.5
│       ├── Doc05WaveModel.lean                                        # Theorems 5.1–5.4
│       ├── Doc06LatticePhaseErgodicity.lean                           # Theorems 6.1–6.6
│       ├── Doc07DualLatticeCycles.lean                                # Theorems 7.1–7.5
│       ├── Doc08TwoAdicStabilizationAndBarriers.lean                  # Theorems 8.1–8.3
│       ├── Doc09HigherMCycles.lean                                    # Theorems 9.1–9.4
│       ├── Doc10ThreeAdicSpectralGap.lean                             # Theorems 10.1–10.3
│       ├── Doc11ShadowDualityAndRepunitDescent.lean                   # Theorems 11.1–11.3
│       ├── Doc12ArbitraryCyclesAndEquivalences.lean                   # Theorems 12.1–12.3
│       ├── CertifiedTraces.lean                                       # 23 proof-carrying 192-bit exponentiation traces
│       ├── Doc13CertifiedExpAndRecordCycles.lean                      # Theorems 13.1–13.3
│       ├── Doc14SharpKorecAndTaoCascade.lean                          # Theorems 14.1–14.3
│       ├── Doc15OmegaFourDivergentAndDeepRepunits.lean                # Theorems 15.1–15.3
│       ├── Doc16CycleArithmeticAndDivisibility.lean                   # Theorems 16.1–16.3
│       ├── CertifiedTraces2.lean                                      # 18 additional 192-bit traces (Docs 18–19)
│       ├── Doc17SternBrocotChristoffel.lean                           # Theorems 17.1–17.3
│       ├── Doc18SternBrocotRenormalization.lean                       # Theorems 18.1–18.3
│       ├── Doc19WorldRecordM91AndArcPartitions.lean                   # Theorems 19.1–19.3 (world-record match m<=91)
│       ├── Doc20MatrixLatticeAndDivisibilityBarriers.lean             # Theorems 20.1–20.3
│       ├── DoubleStepCore.lean                                        # 3-run 2-adic congruence & Double-Step Contraction Lemma
│       ├── DoubleStepCert76.lean (+ 76A..76D)                         # Kernel-verified B=76 clearance table (2,851 classes, rfl)
│       ├── DoubleStepCert118.lean (+ 118A..118L)                      # Kernel-verified B=118 clearance table (6,904 classes, rfl)
│       ├── CertifiedTraces3.lean                                      # 192-bit traces for u49n LMN tail & Doc 22 Zones 1–2
│       ├── Doc21IteratedDoubleStepWorldRecord.lean                    # Theorems 21.1–21.3 (m<=90, m<=93 kernel, m<=96 tower)
│       ├── Doc22IntervalExchangeAndLocalizedChristoffel.lean          # Theorems 22.1–22.3 (2-IET, Zero-Barina 1-Swap, 2B-Window)
│       ├── Doc23SymbolicComplexityAndGlobalDelocalization.lean        # Theorems 23.1–23.5 (Complexity, Macro/Hamming Deloc, +8M, Rotated SB)
│       ├── Doc24HeightSliceComplexityAndUncertainty.lean              # Theorems 24.1–24.4 (Height-Slice, Multi-Valley, Uncertainty, Syracuse)
│       ├── Doc25GlobalBivariateDiophantineEquations.lean              # Theorems 25.1–25.5 (100% Unconditional Bivariate & (p,q)-adic Diophantine Laws)
│       ├── Doc26DivergentComplexityAndCycleMoments.lean               # Theorems 26.1–26.4 (100% Unconditional Divergent Complexity, 2-Adic Defect & Cycle Moments)
│       ├── Doc27GrowthComplexityUncertaintyAndMod12Cycles.lean        # Theorems 27.1–27.4 (100% Unconditional Growth-Complexity Uncertainty, (p,q) Injectivity & Mod-12)
│       ├── Doc28FastGrowingDivergentOrbitBarriers.lean                # Theorems 28.1–28.4 (100% Unconditional Fast-Growing Divergent-Orbit Barriers)
│       └── AxiomAudit.lean                                            # #print axioms audit across all 248 major theorems
├── src/collatz_research/                                              # Zero-dependency Python >=3.10 research library & CLI
│   ├── core.py
│   ├── lattice.py
│   ├── binary_algebra.py
│   ├── decomposition.py
│   ├── waves.py
│   ├── phase_dynamics.py                                              # Phase map, Tao duality, 192-bit traces, records, cycles
│   └── cli.py
├── experiments/
│   ├── structural_study.py                                            # Empirical studies for Monographs 1–5
│   ├── frontier_study.py                                              # Reproducible studies for Monographs 6–28 (25 studies)
│   └── visualize_binomial.py                                          # Terminal visualizer for (2 + 1)^S Pascal expansion
├── tests/
│   └── test_theorems.py                                               # Automated verification suite (60 tests, Docs 01–28)
├── visualizer/
│   └── index.html                                                     # Interactive dual-grid HTML5 visualizer (no server needed)
├── CITATION.cff
├── LICENSE                                                            # MIT (code & Lean formalization)
├── LICENSE-DOCS                                                       # CC BY 4.0 (research notes & scans)
└── pyproject.toml
```

---

## Quick Start

### 1. Verify ALL Theorems (1.1–28.4) in Lean 4

Requires only **Lean 4** (managed automatically via `elan` and `lean/lean-toolchain`; zero Mathlib download required):

```bash
cd lean
lake build
lake env lean CollatzResearch/AxiomAudit.lean
```

Every one of the **248 audited theorems** prints ONLY Lean's core logic (`propext`, `Classical.choice`, `Quot.sound`, or zero axioms) with **zero `sorryAx`**, **zero `Lean.ofReduceBool`**, and **zero custom axioms**.

### 2. Run the Python Theorem Verification Suite

Requires only **Python 3.10+** (zero third-party dependencies):

```bash
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

### 3. Explore via the CLI

```bash
# Monographs 1–5
PYTHONPATH=src python3 -m collatz_research.cli lattice 27
PYTHONPATH=src python3 -m collatz_research.cli trace 31
PYTHONPATH=src python3 -m collatz_research.cli 3x 14205
PYTHONPATH=src python3 -m collatz_research.cli repunit 13 --phases
PYTHONPATH=src python3 -m collatz_research.cli window 130 100
PYTHONPATH=src python3 -m collatz_research.cli binom 5
PYTHONPATH=src python3 -m collatz_research.cli decomp 91 5

# Monographs 6–8
PYTHONPATH=src python3 -m collatz_research.cli phase 27
PYTHONPATH=src python3 -m collatz_research.cli tao-duality 2
PYTHONPATH=src python3 -m collatz_research.cli cycle 4,1 3,3
PYTHONPATH=src python3 -m collatz_research.cli log3 1 --bits 64
PYTHONPATH=src python3 -m collatz_research.cli steiner

# Monographs 9–12
PYTHONPATH=src python3 -m collatz_research.cli m-cycles
PYTHONPATH=src python3 -m collatz_research.cli doeblin 2
PYTHONPATH=src python3 -m collatz_research.cli repunit-drop 63 --u 1
PYTHONPATH=src python3 -m collatz_research.cli arbitrary-cycles

# Monographs 13–16
PYTHONPATH=src python3 -m collatz_research.cli record-cycles
PYTHONPATH=src python3 -m collatz_research.cli korec-793
PYTHONPATH=src python3 -m collatz_research.cli deep-repunits
PYTHONPATH=src python3 -m collatz_research.cli denom-lock

# Monographs 17–28
PYTHONPATH=src python3 -m collatz_research.cli christoffel
PYTHONPATH=src python3 -m collatz_research.cli renorm
PYTHONPATH=src python3 -m collatz_research.cli m91-record
PYTHONPATH=src python3 -m collatz_research.cli matrix-abc
PYTHONPATH=src python3 -m collatz_research.cli m93-record
PYTHONPATH=src python3 -m collatz_research.cli iet2-localized
PYTHONPATH=src python3 -m collatz_research.cli symbolic-delocalization
PYTHONPATH=src python3 -m collatz_research.cli height-slice
PYTHONPATH=src python3 -m collatz_research.cli global-diophantine
PYTHONPATH=src python3 -m collatz_research.cli divergent-moments
PYTHONPATH=src python3 -m collatz_research.cli growth-mod12
PYTHONPATH=src python3 -m collatz_research.cli fast-divergent
```

### 4. Run Reproducible Empirical Studies & Binomial Visualizer

```bash
PYTHONPATH=src python3 experiments/structural_study.py all
PYTHONPATH=src python3 experiments/frontier_study.py all
PYTHONPATH=src python3 experiments/visualize_binomial.py 5 --mode upshift
```

### 5. Open the Interactive Dual-Grid Visualizer

Open [`visualizer/index.html`](visualizer/index.html) directly in any modern browser to interactively explore:
- **2020 Handwritten Lattice** $g(x, -y) = 2^x(y + 1) - 1$ (showing duplicate occurrences, step jumps $\Delta y = 2(y+1)$, and diagonal countdown walks to $H(x, -y) = 3^x(y + 1) - 1$), and
- **2-Adic Odd-Part Matrix** $M(r, c) = (2r + 1) \cdot 2^c$ (highlighting full Collatz trajectories across odd rows and powers of $2$).

---

## License

- **Code & Lean 4 Formalization** (`src/`, `lean/`, `experiments/`, `tests/`, `visualizer/`): [MIT License](LICENSE)
- **Research Documentation & Handwritten Scans** (`docs/`): [CC BY 4.0](LICENSE-DOCS)
