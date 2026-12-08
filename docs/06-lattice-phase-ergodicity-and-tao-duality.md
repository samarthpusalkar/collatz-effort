# 6. Lattice Phase Ergodicity, Constructive Terras–Korec Density-One & Exact 3-Adic Tao Duality

This monograph elevates the 2020 lattice geometry ([Monograph 1](01-lattice-perspective.md)) and right-$k$ countdown ([Monograph 3](03-structural-dynamics.md)) into a complete ergodic, probabilistic, and $3$-adic operator theory. We introduce the **Lattice Phase Map** $P(t)$, prove an exact $(2,3)$-adic valuation conservation law, construct completely elementary pure-$\mathbb{N}$ proofs of the **Terras (1976)** and **Korec (1994)** density-one theorems, and establish an **exact operator-algebraic half-shift duality** ($\Psi \stackrel{d}{=} 2^{-1}\Gamma$) linking our Lattice Phase stationary measure directly to **Terence Tao's (2019/2022)** $3$-adic Syracuse random variable.

Every theorem in this monograph is machine-verified with zero `sorry` and zero custom axioms in [`lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean`](../lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean) and computationally corroborated in [`src/collatz_research/phase_dynamics.py`](../src/collatz_research/phase_dynamics.py).

---

## 1. The Lattice Phase Map $P(t)$ and Exact $(2,3)$-Adic Conservation

Recall from Theorem 1.1 and Theorem 1.3 that every odd positive integer $t$ admits a unique canonical lattice representation

$$t = g(x, -y) = 2^x(y + 1) - 1, \qquad x = \mathrm{rk}(t) = \nu_2(t + 1) \ge 1, \qquad y \text{ even},$$

and that $x$ iterations of the shortened Collatz map $T(n) = (3n+1)/2$ (for odd $n$) or $n/2$ (for even $n$) carry $t$ diagonally up to the even peak

$$H(x, -y) = 3^x(y + 1) - 1.$$

Because $H(x, -y)$ is strictly even (Theorem 1.3(3)), it immediately undergoes $\ell = \nu_2(H(x, -y)) \ge 1$ consecutive halvings to reach the next local minimum.

### Definition 6.1 (The Lattice Phase Map)

For any odd positive integer $t$, let $x = \mathrm{rk}(t) = \nu_2(t + 1)$, $y = (t + 1)/2^x - 1$, and $H = 3^x(y + 1) - 1$. Define the downward halving depth $\ell(t) = \nu_2(H) \ge 1$ and the **Lattice Phase Map** $P : 2\mathbb{N} + 1 \to 2\mathbb{N} + 1$ by:

$$P(t) = \mathrm{odd}(H) = \frac{3^x(y + 1) - 1}{2^{\ell(t)}}.$$

Each application of $P$ compresses an entire **ascent–descent macro-cycle** ($x$ consecutive upward odd steps followed by $\ell$ consecutive downward halvings) into a single local-minimum-to-local-minimum transition.

---

### Theorem 6.1 (Lattice Phase Affine Law & Exact $(2,3)$-Adic Valuation Conservation)

*Lean 4 verification:* [`theorem_6_1_lattice_phase_laws`](../lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean)

For every odd positive integer $t$ with $x = \mathrm{rk}(t) \ge 1$ and $\ell = \ell(t) \ge 1$:

1. **Shortened-map equivalence:** $T^{(x + \ell)}(t) = P(t)$ (equivalently $2x + \ell$ standard Collatz steps).
2. **Exact affine phase law:**
   $$2^{x + \ell} P(t) = 3^x t + (3^x - 2^x).$$
3. **Exact $(2,3)$-adic valuation conservation:**
   $$\nu_3\!\big(2^\ell P(t) + 1\big) = \nu_2(t + 1) + \nu_3(t + 1).$$
4. **Coprimality to $3$:** $P(t) \not\equiv 0 \pmod{3}$ for every odd $t \ge 1$.

**Proof.**
1. By Theorem 1.3, $T^{(x)}(t) = H = 2^\ell P(t)$. Since $2^\ell \mid H$ and $P(t)$ is odd, $\ell$ further applications of $T$ divide by $2^\ell$, yielding $T^{(x+\ell)}(t) = P(t)$.
2. Multiplying $2^\ell P(t) + 1 = 3^x(y + 1)$ by $2^x$ and substituting $2^x(y + 1) = t + 1$ gives:
   $$2^{x + \ell} P(t) + 2^x = 3^x(t + 1) \implies 2^{x + \ell} P(t) = 3^x t + (3^x - 2^x).$$
3. By definition of $H = 2^\ell P(t)$, we have $2^\ell P(t) + 1 = 3^x(y + 1)$. Taking $3$-adic valuations:
   $$\nu_3\!\big(2^\ell P(t) + 1\big) = x + \nu_3(y + 1).$$
   Since $t + 1 = 2^x(y + 1)$ and $\gcd(2^x, 3) = 1$, we have $\nu_3(y + 1) = \nu_3(t + 1)$ and $x = \nu_2(t + 1)$, yielding $\nu_3(2^\ell P(t) + 1) = \nu_2(t + 1) + \nu_3(t + 1)$.
4. Because $x \ge 1$, $3 \mid 3^x(y + 1) = 2^\ell P(t) + 1$, so $2^\ell P(t) \equiv -1 \pmod{3}$. Hence $3 \nmid P(t)$. $\square$

> **Interpretation of Part (3):** A lattice phase converts $2$-adic depth of $t + 1$ directly into $3$-adic depth of $H + 1 = 2^\ell P(t) + 1$ with **zero loss**: every trailing `1` bit annihilated during the upward countdown adds $+1$ to the $3$-adic valuation of $H + 1$.

#### Worked Example: The Famous $n = 27$ Trajectory in 17 Lattice Phases

While $n = 27$ requires $111$ standard Collatz steps (and $41$ odd steps), its entire flight compresses into just **17 applications of $P$** (reproducible via `PYTHONPATH=src python3 -m collatz_research.cli phase 27`):

| Phase | $t_i$ | $x = \mathrm{rk}(t_i)$ | $y$ | Peak $H_i$ | $\ell_i$ | $t_{i+1} = P(t_i)$ | $\nu_3(H_i + 1) = \nu_2(t_i+1) + \nu_3(t_i+1)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 27 | 2 | 6 | 62 | 1 | 31 | $2 = 2 + 0$ |
| 2 | 31 | 5 | 0 | 242 | 1 | 121 | $5 = 5 + 0$ |
| 3 | 121 | 1 | 60 | 182 | 1 | 91 | $1 = 1 + 0$ |
| 4 | 91 | 2 | 22 | 206 | 1 | 103 | $2 = 2 + 0$ |
| 5 | 103 | 3 | 12 | 350 | 1 | 175 | $3 = 3 + 0$ |
| 6 | 175 | 4 | 10 | 890 | 1 | 445 | $4 = 4 + 0$ |
| 7 | 445 | 1 | 222 | 668 | 2 | 167 | $1 = 1 + 0$ |
| 8 | 167 | 3 | 20 | 566 | 1 | 283 | $4 = 3 + 1$ |
| 9 | 283 | 2 | 70 | 638 | 1 | 319 | $2 = 2 + 0$ |
| 10 | 319 | 6 | 4 | 3644 | 2 | 911 | $6 = 6 + 0$ |
| 11 | 911 | 4 | 56 | 4616 | 3 | 577 | $5 = 4 + 1$ |
| 12 | 577 | 1 | 288 | 866 | 1 | 433 | $1 = 1 + 0$ |
| 13 | 433 | 1 | 216 | 650 | 1 | 325 | $1 = 1 + 0$ |
| 14 | 325 | 1 | 162 | 488 | 3 | 61 | $1 = 1 + 0$ |
| 15 | 61 | 1 | 30 | 92 | 2 | 23 | $1 = 1 + 0$ |
| 16 | 23 | 3 | 2 | 80 | 4 | 5 | $4 = 3 + 1$ |
| 17 | 5 | 1 | 2 | 8 | 3 | 1 | $2 = 1 + 1$ |

---

## 2. Exact Parity Vector Bijection & Bernoulli-Shift Structure on $\mathbb{Z}_2$

For any $n \in \mathbb{N}$ and $N \ge 0$, encode the first $N$ shortened-Collatz parities as an $N$-bit integer:

$$\Phi_N(n) = \sum_{j=0}^{N-1} \big(T^{(j)}(n) \bmod 2\big) \cdot 2^j \in \{0, 1, \dots, 2^N - 1\}.$$

Let $K_N(n) = \omega(\Phi_N(n))$ denote the number of odd steps among $T^{(0)}(n), \dots, T^{(N-1)}(n)$.

### Theorem 6.2 (Exact Parity Vector Bijection & Trajectory Equation)

*Lean 4 verification:* [`theorem_6_2_parityVec_injective`](../lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean), [`theorem_6_2_parityVec_surjective`](../lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean), [`trajectory_equation`](../lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean)

For every $N \ge 0$:

1. **Mod-$2^N$ periodicity & shift linearity:** For all $n, q \in \mathbb{N}$,
   $$\Phi_N(n + q \cdot 2^N) = \Phi_N(n), \qquad T^{(N)}(n + q \cdot 2^N) = T^{(N)}(n) + q \cdot 3^{K_N(n)}.$$
2. **Exact bijection:** $\Phi_N : \{0, 1, \dots, 2^N - 1\} \to \{0, 1, \dots, 2^N - 1\}$ is a **bijection**. Consequently, the $2$-adic extension $\Phi : \mathbb{Z}_2 \to \mathbb{Z}_2$ is a measure-preserving homeomorphism conjugating $T$ to the binary shift on $\mathbb{Z}_2$.
3. **Exact trajectory decomposition:** There exists a non-negative shift integer $B_N(n)$ (depending only on $\Phi_N(n)$) satisfying:
   $$2^N T^{(N)}(n) = 3^{K_N(n)} n + B_N(n), \qquad 0 \le B_N(n) < 3^{K_N(n)} \cdot 2^N.$$

**Proof.**
Part (1) follows by induction on $N$: at each step $j$, $2^{N-j} \cdot q \cdot 3^{K_j(n)}$ is even for $j < N$, so the parity of $T^{(j)}$ is unchanged and the perturbation multiplies by $3/2$ (odd step) or $1/2$ (even step).

Part (2) follows by induction on $N$: for the inductive step $N \to N + 1$, shifting $n \mapsto n + 2^N$ preserves the low $N$ bits $\Phi_N(n)$ while flipping the $N$-th bit $T^{(N)}(n) \bmod 2$ because $3^{K_N(n)}$ is strictly odd! Hence every $N$-bit prefix lifts to exactly two $(N+1)$-bit parity vectors, proving both injectivity and surjectivity.

Part (3) follows by induction on $N$: for an even step, $B_{N+1}(n) = B_N(n) < 3^{K_N} 2^N < 3^{K_N} 2^{N+1}$; for an odd step, $B_{N+1}(n) = 3 B_N(n) + 2^N < 3 \cdot 3^{K_N} 2^N + 2^N \le 3^{K_N+1} 2^{N+1}$. $\square$

### Corollary 6.2.1 (i.i.d. $\mathrm{Geom}(1/2) \otimes \mathrm{Geom}(1/2)$ Law of the Lattice Phase Map)

Under the Haar probability measure on $\mathbb{Z}_2^{\mathrm{odd}}$, Theorem 6.2 implies that the parity stream $(T^{(j)}(t) \bmod 2)_{j \ge 0}$ consists of i.i.d. $\mathrm{Bernoulli}(1/2)$ bits conditioned on starting with $1$. Grouping consecutive `1`-runs (length $x_i$) and consecutive `0`-runs (length $\ell_i$) shows that the phase parameter pairs $(x_i, \ell_i)_{i \ge 0}$ generated by $P$ are **exact i.i.d. $\mathrm{Geom}(1/2) \times \mathrm{Geom}(1/2)$ random variables** on $\mathbb{N}^+ \times \mathbb{N}^+$:

$$\mathbb{P}(x_i = k,\; \ell_i = m) = 2^{-(k + m)} \qquad (k, m \ge 1).$$

In particular, each lattice phase has mean ascent $\mathbb{E}[x] = 2$, mean descent $\mathbb{E}[\ell] = 2$, and strictly negative mean log-drift:

$$\mathbb{E}\!\left[\log\!\left(\frac{3^x}{2^{x + \ell}}\right)\right] = 2\log 3 - 4\log 2 = 2\log\!\left(\frac{3}{4}\right) \approx -0.575364 < 0.$$

---

## 3. Lattice Phase MGF & Pure-$\mathbb{N}$ Exponential Markov Decay

The exact moment generating function (MGF) of a single lattice phase multiplier $3^x / 2^{x + \ell}$ under $(x, \ell) \sim \mathrm{Geom}(1/2) \otimes \mathrm{Geom}(1/2)$ evaluates in closed form:

$$M(\lambda) = \mathbb{E}\!\left[\left(\frac{3^x}{2^{x+\ell}}\right)^\lambda\right] = \left(\sum_{k=1}^\infty \frac{3^{\lambda k}}{2^{(1+\lambda)k}}\right)\!\left(\sum_{m=1}^\infty \frac{1}{2^{(1+\lambda)m}}\right) = \frac{3^\lambda}{\big(2^{1+\lambda} - 3^\lambda\big)\big(2^{1+\lambda} - 1\big)}$$

valid for all $\lambda > \lambda_* = -\frac{\log 2}{\log(3/2)} \approx -1.7095$. Remarkably, $M(0) = M(1) = 1$, and $M(\lambda) < 1$ strictly on the entire open interval $(0, 1)$, achieving its minimum near $\lambda = 1/2$:

| $\lambda$ | Exact / Numerical $M(\lambda)$ | Interpretation |
|---:|---:|---|
| $0.00$ | $1.00000000$ | Trivial normalization |
| $0.25$ | $0.89874594$ | Strictly contractive |
| **$0.50$** | **$0.86401907$** | **Near-optimal contraction ($< 7/8 = 0.875$)** |
| $0.75$ | $0.88962877$ | Strictly contractive |
| $1.00$ | $1.00000000$ | Conservation of $\mathbb{E}[3^x / 2^{x+\ell}] = 1$ |

To formalize exponential tail decay in **pure Lean 4 without real numbers, logarithms, or Mathlib**, we lift the Chernoff/Markov bound directly into an exact integer inequality over all $2^N$ parity vectors!

Define for any $N, C \in \mathbb{N}$ the count of "bad" $N$-bit parity vectors:

$$B(N, C) = \Big|\big\{v \in \{0, \dots, 2^N - 1\} : 3^{\omega(v)} \ge 2^C\big\}\Big|.$$

### Theorem 6.3 (Pure-$\mathbb{N}$ Generic Exponential Markov Decay)

*Lean 4 verification:* [`theorem_6_3_generic_markov_decay`](../lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean)

Let $a, b, r, c, d, m \in \mathbb{N}$ with $r \ge 1$ and $3 b^r \le a^r$ (so $a/b \ge 3^{1/r}$, acting as a rational upper approximation to $3^\lambda$ at $\lambda = 1/r$). Then:

$$\big(B(dm,\, cm)\big)^r \cdot \big(2^{rd + c} b^{rd}\big)^m \;\le\; (a + b)^{rdm} \cdot \big(2^{dm}\big)^r.$$

Equivalently, the bad parity fraction decays exponentially whenever $(a+b)^{rd} < 2^{rd+c} b^{rd}$:

$$\left(\frac{B(dm,\, cm)}{2^{dm}}\right)^r \;\le\; \left(\frac{(a + b)^{rd}}{2^{rd + c} b^{rd}}\right)^m.$$

**Proof.** Set $N = dm$, $C = cm$, and define the positive integer weight $f(v) = a^{\omega(v)} b^{N - \omega(v)}$ on $v \in \{0, \dots, 2^N - 1\}$. By the binomial theorem over binary strings (`weighted_popcount_sum`):

$$\sum_{v=0}^{2^N - 1} f(v) = \sum_{k=0}^{N} \binom{N}{k} a^k b^{N-k} = (a + b)^N.$$

Whenever $v$ is bad ($2^C \le 3^{\omega(v)}$), multiplying by $b^{rN}$ and applying $3 b^r \le a^r$ gives:

$$2^C b^{rN} \le 3^{\omega(v)} b^{rN} = (3 b^r)^{\omega(v)} (b^r)^{N - \omega(v)} \le (a^r)^{\omega(v)} (b^r)^{N - \omega(v)} = f(v)^r.$$

Applying the pure-$\mathbb{N}$ $r$-th-power Markov inequality (`nat_pow_markov`) yields

$$B(N, C)^r \cdot 2^C b^{rN} \le \left(\sum_{v=0}^{2^N - 1} f(v)\right)^r = (a + b)^{rN}.$$

Multiplying both sides by $(2^N)^r = 2^{rdm}$ and collecting powers of $m$ produces the stated identity. $\square$

---

## 4. Constructive Terras (1976) & Korec (1994) Density-One Theorems

### Theorem 6.4 (Terras's 1976 Density-One Stopping Time Theorem — Explicit Bounds)

*Lean 4 verification:* [`terras_drop_of_good_parity`](../lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean), [`theorem_6_4_terras_explicit_decay`](../lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean), [`theorem_6_4_terras_density_one`](../lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean)

1. **Deterministic drop criterion:** If $n \ge 3^N \cdot 2^N$ and $3^{K_N(n)} < 2^N$, then $T^{(N)}(n) < n$ (so $n$ has finite stopping time $\sigma(n) \le N$).
2. **Explicit exponential decay:** For every $N \ge 0$,
   $$\left(\frac{B(N, N)}{2^N}\right)^2 \le \left(\frac{121}{128}\right)^N \qquad \text{and} \qquad \left(\frac{B(N, N)}{2^N}\right)^2 \le \left(\frac{1681}{1800}\right)^N.$$
3. **Asymptotic natural density $1$:** For every integer precision $Q \ge 1$, there exists $N$ such that fewer than $1/Q$ of all residue classes modulo $2^N$ fail to satisfy $T^{(N)}(n) < n$ for all $n \ge 3^N 2^N$. Thus the set of positive integers with finite stopping time has natural density $1$.

**Proof.**
1. By Theorem 6.2(3), $2^N T^{(N)}(n) = 3^{K_N} n + B_N(n)$ with $B_N(n) < 3^N 2^N \le n$. Since $2^N - 3^{K_N} \ge 1$, we have $3^{K_N} n + B_N(n) < 3^{K_N} n + n \le 2^N n$, so $T^{(N)}(n) < n$.
2. Substitute $(c, d, r) = (1, 1, 2)$ into Theorem 6.3:
   - Choosing $(a, b) = (7, 4)$ gives $3 \cdot 4^2 = 48 \le 49 = 7^2$ and $(7+4)^2 / (2^3 \cdot 4^2) = 121 / 128$.
   - Choosing $(a, b) = (26, 15)$ gives $3 \cdot 15^2 = 675 \le 676 = 26^2$ and $(26+15)^2 / (2^3 \cdot 15^2) = 1681 / 1800 \approx 0.93389$.
3. By pure-$\mathbb{N}$ Bernoulli growth (`pow_ratio_arbitrarily_small`), for $p = 121 < 128 = q$, choosing $N = Q^2 \cdot 121 + 1$ guarantees $Q^2 \cdot 121^N < 128^N$, whence $Q \cdot B(N, N) < 2^N$. $\square$

Exact computational comparison (`experiments/frontier_study.py`):

| $N$ | Exact bad fraction $B(N,N)/2^N$ | Bound $(1681/1800)^{N/2}$ | Bound $(121/128)^{N/2}$ |
|---:|---:|---:|---:|
| 8 | $0.144531$ | $0.760643$ | $0.798549$ |
| 16 | $0.105057$ | $0.578578$ | $0.637681$ |
| 24 | $0.075795$ | $0.440091$ | $0.509219$ |
| 32 | $0.055092$ | $0.334752$ | $0.406637$ |
| 40 | $0.040345$ | $0.254627$ | $0.324719$ |

---

### Theorem 6.5 (Korec's 1994 Sublinear Contraction Density-One Theorems: $\theta = 7/8, 5/6, 4/5$)

*Lean 4 verification:* [`korec_dyadic_contraction`](../lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean), [`theorem_6_5_korec_explicit_bounds`](../lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean), [`theorem_6_5_korec_contraction_ratios`](../lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean), [`theorem_6_5_korec_4_5_density_one`](../lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean)

1. **Dyadic sublinear contraction criterion:** For any $c, d, m \in \mathbb{N}$ and $n \in [2^{dm},\, 2^{dm+1})$, if $3^{K_{dm}(n)} < 2^{cm}$, then
   $$T^{(dm)}(n) < 3 \cdot 2^{cm} \le 3 \, n^{c/d}.$$
2. **Constructive exponential decay for $\theta = c/d \in \{7/8,\; 5/6,\; 4/5\}$:** Applying Theorem 6.3 with the kernel-checked rational parameters below gives strict exponential decay of the exception density on $[2^{dm}, 2^{dm+1})$ to $0$:

| Exponent $\theta = c/d$ | $(a, b, r)$ | Verification $3 b^r \le a^r$ | Contraction Ratio Inequality (verified by `decide`) |
|---:|---|---|---|
| $7/8 = 0.8750$ | $(13, 9, 3)$ | $3 \cdot 9^3 = 2187 \le 2197 = 13^3$ | $22^{24} < 2^{31} \cdot 9^{24}$ |
| $5/6 \approx 0.8333$ | $(41, 35, 7)$ | $3 \cdot 35^7 \le 41^7$ | $76^{42} < 2^{47} \cdot 35^{42}$ |
| **$4/5 = 0.8000$** | $(36, 35, 39)$ | $3 \cdot 35^{39} \le 36^{39}$ | $71^{195} < 2^{199} \cdot 35^{195}$ |

3. **Density-one limit at $\theta = 4/5 = 0.80$:** For every precision $Q \ge 1$, there exists $m$ such that fewer than $1/Q$ of all integers in $[2^{5m}, 2^{5m+1})$ fail $T^{(5m)}(n) < 3 \cdot 2^{4m} \le 3\, n^{0.80}$ — within $0.0075$ of Korec's sharp threshold $\log 3 / \log 4 \approx 0.792481$.

**Proof.** For (1), since $n < 2 \cdot 2^{dm}$ and $3^{K_{dm}(n)} < 2^{cm}$, Theorem 6.2(3) gives:
$$2^{dm} T^{(dm)}(n) = 3^{K_{dm}(n)} n + B_{dm}(n) < 2^{cm} \cdot 2 \cdot 2^{dm} + 2^{cm} \cdot 2^{dm} = 3 \cdot 2^{cm} \cdot 2^{dm}.$$
Canceling $2^{dm}$ gives $T^{(dm)}(n) < 3 \cdot 2^{cm} \le 3\, n^{c/d}$. Parts (2)–(3) instantiate Theorem 6.3 and `pow_ratio_arbitrarily_small` directly. $\square$

---

## 5. Exact Operator-Algebraic Half-Shift Duality with Terence Tao's (2019/2022) $3$-Adic Syracuse Measure

In his breakthrough paper *Almost all orbits of the Collatz map attain almost bounded values* (Forum of Mathematics, Pi, 2022), **Terence Tao** introduced the **Syracuse random variable** $\Gamma \in \mathbb{Z}_3^\times$ as the stationary limit of the $3$-adic Markov chain driven by the Syracuse map $C(x) = (3x + 1)/2^v$ with i.i.d. $v \sim \mathrm{Geom}(1/2)$ on $(\mathbb{Z}/3^r\mathbb{Z})^\times$:

$$x \;\longmapsto\; \frac{3x + 1}{2^v} \bmod 3^r, \qquad \mathbb{P}(v = j) = 2^{-j} \quad (j \ge 1).$$

Analogously, by Corollary 6.2.1, our **Lattice Phase Map** $P$ induces a canonical $3$-adic Markov chain on $(\mathbb{Z}/3^r\mathbb{Z})^\times$ with stationary random variable $\Psi \in \mathbb{Z}_3^\times$:

$$t \;\longmapsto\; \frac{3^x t + (3^x - 2^x)}{2^{x + \ell}} \bmod 3^r, \qquad \mathbb{P}(x = k,\, \ell = m) = 2^{-(k + m)} \quad (k, m \ge 1).$$

At first glance, the Syracuse transition (1 geometric variable $v$) and the Lattice Phase transition (2 independent geometric variables $x, \ell$ with $3^x$ exponentiation) look structurally different. **Surprisingly, they are exact algebraic half-shifts of each other to ALL $3$-adic orders $3^r$!**

### Theorem 6.6 (Exact Operator-Algebraic Half-Shift Duality: $\Psi \stackrel{d}{=} 2^{-1}\Gamma$)

*Lean 4 verification:* [`theorem_6_6_operator_half_shift_duality`](../lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean) (0 axioms!), [`theorem_6_6_S1_iter_matches_lattice_collapse`](../lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean)

On the space $V_r = \mathbb{Q}[(\mathbb{Z}/3^r\mathbb{Z})^\times]$ of probability distributions on $(\mathbb{Z}/3^r\mathbb{Z})^\times$, define the two pushforward operators:
- $S_1(a) = (3a + 1) \cdot 2^{-1} \bmod 3^r$ (the $v = 1$ upward countdown step), and
- $M_2(a) = a \cdot 2^{-1} \bmod 3^r$ (multiplication by $2^{-1}$, i.e., a downward halving).

Set $A = \frac{1}{2} S_1$ and $B = \frac{1}{2} M_2$. Then:

1. **Exact spectral invertibility:** Both $I - A$ and $I - B$ are strictly invertible on $V_r$ (since $A$ and $B$ have spectral radius $1/2 < 1$; indeed, $S_1$ contracts every residue to $-1 \pmod{3^r}$ in at most $r$ steps via $S_1^k(a) + 1 = (3/2)^k(a + 1)$, while $M_2$ has finite order $\varphi(3^r) = 2 \cdot 3^{r-1}$).
2. **Transfer operator identities:**
   - Tao's Syracuse transfer operator is $T_{\mathrm{Syr}} = \sum_{v=1}^\infty 2^{-v} M_2^{v-1} S_1 = (I - B)^{-1} A$, so its unique stationary measure $\mu = \pi_{\mathrm{Syr}}$ satisfies the symmetric **two-term renewal equation**:
     $$\mu = A\mu + B\mu \iff (I - A)\mu = B\mu \iff (I - B)\mu = A\mu.$$
   - Because iterating $S_1$ exactly $x$ times reproduces the Lattice Collapse $2^x(a_x + 1) = 3^x(t + 1)$ (`theorem_6_6_S1_iter_matches_lattice_collapse`), the Lattice Phase transfer operator is:
     $$T_{\mathrm{LatP}} = \sum_{x=1}^\infty \sum_{\ell=1}^\infty 2^{-(x+\ell)} M_2^\ell S_1^x = B(I - B)^{-1} A(I - A)^{-1}.$$
3. **Exact half-shift fixed-point theorem:** The normalized half-shifted measure $\nu = 2 B\mu = M_2 \mu$ is the **exact unique stationary distribution** of $T_{\mathrm{LatP}}$:
   $$T_{\mathrm{LatP}}(B\mu) = B(I - B)^{-1} A(I - A)^{-1} B\mu = B(I - B)^{-1} A\mu = B(I - B)^{-1}(I - B)\mu = B\mu.$$
4. **Distributional & spectral equivalence:** In $\mathbb{Z}_3^\times$,
   $$\Psi \;\stackrel{d}{=}\; 2^{-1} \Gamma, \qquad \pi_{\mathrm{LatP}}(a) = \pi_{\mathrm{Syr}}\!\big(2a \bmod 3^r\big) \quad \forall\, a \in (\mathbb{Z}/3^r\mathbb{Z})^\times,$$
   and their $3$-adic Fourier transforms satisfy $\big|\widehat{\Psi}(\xi)\big| = \big|\widehat{\Gamma}(2^{-1}\xi)\big|$ identically for all $\xi \in \mathbb{Z}/3^r\mathbb{Z}$.

**Proof.** Part (3) is literally the four-step algebraic cancellation proved with **zero axioms** in `theorem_6_6_operator_half_shift_duality`:
$$B(I - B)^{-1} A(I - A)^{-1} (B\mu) = B(I - B)^{-1} A(I - A)^{-1}(I - A)\mu = B(I - B)^{-1} A\mu = B(I - B)^{-1}(I - B)\mu = B\mu.$$
Uniqueness of the stationary distribution follows from ergodicity of $T_{\mathrm{LatP}}$ on $(\mathbb{Z}/3^r\mathbb{Z})^\times$ (since $2$ is a primitive root modulo $3^r$, $M_2$ acts transitively on all $2 \cdot 3^{r-1}$ units). Because $\pi_{\mathrm{LatP}} = M_2 \pi_{\mathrm{Syr}}$ is a probability distribution pushing $\Gamma$ forward by $x \mapsto 2^{-1} x$, we have $\pi_{\mathrm{LatP}}(a) = \pi_{\mathrm{Syr}}(2a \bmod 3^r)$ and $\widehat{\Psi}(\xi) = \mathbb{E}[e(\xi \cdot 2^{-1}\Gamma / 3^r)] = \widehat{\Gamma}(2^{-1}\xi)$. $\square$

### Exact Rational Verification (`src/collatz_research/phase_dynamics.py`)

Solving $(I - T_{\mathrm{Syr}})\pi_{\mathrm{Syr}} = 0$ and $(I - T_{\mathrm{LatP}})\pi_{\mathrm{LatP}} = 0$ in exact arbitrary-precision `fractions.Fraction` arithmetic confirms exact equality at every order (`PYTHONPATH=src python3 -m collatz_research.cli tao-duality 2`):

- **Order $r = 1$ ($\bmod 3$):** $\pi_{\mathrm{LatP}}(1) = \frac{2}{3} = \pi_{\mathrm{Syr}}(2)$, $\pi_{\mathrm{LatP}}(2) = \frac{1}{3} = \pi_{\mathrm{Syr}}(1)$.
- **Order $r = 2$ ($\bmod 9$):**

| Residue $a \in (\mathbb{Z}/9\mathbb{Z})^\times$ | Exact $\pi_{\mathrm{LatP}}(a)$ | $2a \bmod 9$ | Exact $\pi_{\mathrm{Syr}}(2a \bmod 9)$ |
|---:|---:|---:|---:|
| $1$ | **$16/63$** | $2$ | **$16/63$** |
| $2$ | **$11/63$** | $4$ | **$11/63$** |
| $4$ | **$22/63$** | $8$ | **$22/63$** |
| $5$ | **$8/63$** | $1$ | **$8/63$** |
| $7$ | **$4/63$** | $5$ | **$4/63$** |
| $8$ | **$2/63$** | $7$ | **$2/63$** |

- **Isospectral $3$-adic Fourier Decay** ($\max_{3 \nmid \xi} |\widehat{\Psi}(\xi)| = \max_{3 \nmid \xi} |\widehat{\Gamma}(\xi)|$):

| Order $r$ | Modulus $3^r$ | Units $\varphi(3^r)$ | Exact Rational Match | $\max_{3 \nmid \xi} |\widehat{\Gamma}(\xi)|$ | $\max_{3 \nmid \xi} |\widehat{\Psi}(\xi)|$ |
|---:|---:|---:|:---:|---:|---:|
| 1 | 3 | 2 | **Exact** | $0.57735027$ | $0.57735027$ |
| 2 | 9 | 6 | **Exact** | $0.37792363$ | $0.37792363$ |
| 3 | 27 | 18 | **Exact** | $0.25223684$ | $0.25223684$ |

### Conceptual Bridge to Tao (2019/2022)

Theorem 6.6 explains why the 2020 Lattice Perspective connects seamlessly to modern analytic number theory:
1. The **Renewal Decomposition** $\mu = A\mu + B\mu$ says that a typical Syracuse odd state is either at the start of a new downward step ($B\mu = \frac{1}{2}\Psi$, i.e., a **local minimum / lattice phase start** $t_i$) or in the middle of an upward right-$k$ countdown ($A\mu$).
2. Consequently, **every non-trivial $3$-adic Fourier decay bound** proved by Tao (2019/2022) for the Syracuse random variable $\Gamma$ — namely $|\widehat{\Gamma}(\xi)| \ll_A (3^r)^{-A}$ for every $A > 0$, which is the engine behind his theorem that $\liminf_{m \to \infty} C^{(m)}(n) < f(n)$ for every $f(n) \to \infty$ on a set of **logarithmic density $1$** — transfers **verbatim and losslessly** to the Lattice Phase stationary variable $\Psi$!
3. Intuitively, sampling a Collatz trajectory only at its local minima (the Lattice Phase orbit $P^{(m)}(t)$) preserves 100% of the $3$-adic equidistribution signal while collapsing every $\mathrm{rk}$-countdown into a single affine jump.
