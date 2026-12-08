# 7. Dual Lattice $m$-Cycle Theory, Baker-Free Repunit Exclusions & Steiner 1-Cycle Bounds

This monograph applies the **Lattice Phase Map** $P(t)$ ([Monograph 6](06-lattice-phase-ergodicity-and-tao-duality.md)) to the Collatz cycle problem. Because every periodic Collatz orbit alternates between upward $\mathrm{rk}$-countdown runs of length $k_i$ and downward halving runs of length $\ell_i$, a Collatz "$m$-cycle" (a circuit with $m$ local minima, as studied by Steiner 1977, Simons–de Weger 2005, and Hercher 2023) is **precisely a periodic orbit of period $m$ of the Lattice Phase Map $P$**.

We derive the exact **Dual Lattice $m$-Cycle Equation** for arbitrary $m \ge 1$, prove unconditional Baker-free exclusions for multiples of $3$ and all repunit 1-cycles and 2-cycles, construct a completely pure-$\mathbb{N}$ convergent-determinant certificate excluding **all Collatz 1-cycles up to $k \le 15600$** (past the Laurent–Mignotte–Nesterenko 1995 crossover), formalize **Steiner's (1977) Global 1-Cycle Theorem**, and pinpoint the exact divisibility barrier blocking arbitrary-$m$ cycle proofs.

All results are machine-verified with zero `sorry` and zero custom axioms in [`lean/CollatzResearch/Doc07DualLatticeCycles.lean`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean) and computationally tested in [`src/collatz_research/phase_dynamics.py`](../src/collatz_research/phase_dynamics.py).

---

## 1. The Exact Dual Lattice $m$-Cycle Equation

Suppose an odd trajectory executes $m \ge 1$ lattice phases with parameters $(k_0, \ell_0), (k_1, \ell_1), \dots, (k_{m-1}, \ell_{m-1})$ ($k_i, \ell_i \ge 1$), visiting local minima $t_0 \to t_1 \to \dots \to t_m$, where each local minimum has lattice representation $t_i = 2^{k_i}(y_i + 1) - 1$ and transitions via $2^{\ell_i} t_{i+1} = 3^{k_i}(y_i + 1) - 1$.

Define the cumulative upward counts, total steps, and partial step sums:

$$K_j = \sum_{r=0}^{j-1} k_r \quad (K = K_m), \qquad L = \sum_{r=0}^{m-1} \ell_r, \qquad S_j = \sum_{r=0}^{j-1} (k_r + \ell_r) \quad (S_0 = 0).$$

### Theorem 7.1 (Exact Dual Lattice Chain & $m$-Cycle Equations)

*Lean 4 verification:* [`theorem_7_1_dual_chain_identity`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean), [`theorem_7_1_dual_lattice_m_cycle`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean), [`theorem_7_1_1cycle_eq`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean), [`theorem_7_1_2cycle_eq`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean)

1. **General $m$-phase chain identity:** Along any valid lattice chain $t_0 \to t_1 \to \dots \to t_m$,
   $$2^{K + L}(t_m + 1) = 3^K(t_0 + 1) + \sum_{i=0}^{m-1} 3^{K - K_{i+1}} 2^{S_i + k_i}\big(2^{\ell_i} - 1\big).$$
2. **Exact Dual Lattice $m$-Cycle Equation:** If the chain closes ($t_m = t_0 = 2^{k_0}(y_0 + 1) - 1$ in $\mathbb{N}^+$), then $3^K < 2^{K + L}$ strictly, and dividing out $2^{k_0}$ yields:
   $$\big(2^{K + L} - 3^K\big)(y_0 + 1) = \sum_{i=0}^{m-1} 3^{K - K_{i+1}} 2^{S_i + k_i - k_0}\big(2^{\ell_i} - 1\big).$$
3. **Specializations:**
   - **$m = 1$ (1-cycles / circuits):**
     $$\big(2^{k + \ell} - 3^k\big)(y_0 + 1) = 2^\ell - 1.$$
   - **$m = 2$ (2-cycles):**
     $$\big(2^{k_0 + k_1 + \ell_0 + \ell_1} - 3^{k_0 + k_1}\big)(y_0 + 1) = 3^{k_1}\big(2^{\ell_0} - 1\big) + 2^{\ell_0 + k_1}\big(2^{\ell_1} - 1\big).$$

**Proof.** For a single phase $(k, \ell)$ from $t = 2^k(y + 1) - 1$ to $t'$ with $2^\ell t' = 3^k(y + 1) - 1$, adding $2^\ell$ and multiplying by $2^k$ gives:
$$2^{k + \ell}(t' + 1) = 2^k\big(2^\ell t' + 2^\ell\big) = 2^k\big(3^k(y + 1) + 2^\ell - 1\big) = 3^k(t + 1) + 2^k(2^\ell - 1).$$
Iterating this affine step on $t_i + 1$ by induction on $m$ immediately yields Part (1). Setting $t_m = t_0$, substituting $t_0 + 1 = 2^{k_0}(y_0 + 1)$, and noting that every summand in Part (1) has $S_i + k_i \ge k_0$ allows exact cancellation of $2^{k_0}$ from every term. Since $y_0 + 1 \ge 1$ and the right-hand side is strictly positive ($\ell_0 \ge 1 \implies 2^{\ell_0} - 1 \ge 1$), we must have $2^{K + L} > 3^K$. $\square$

### Remarkable $\mathbb{Z}^+$ vs. $\mathbb{Z}^-$ Symmetry: Every Known Integer Cycle Has $|y_0 + 1| = 1$

Because the Dual Lattice $m$-Cycle Equation is a purely algebraic identity in $\mathbb{Z}$ (allowing $y_0 + 1 < 0$ when $2^{K + L} - 3^K < 0$), it unifies ALL known positive and negative Collatz cycles in $\mathbb{Z}$! Evaluating via `PYTHONPATH=src python3 -m collatz_research.cli cycle ...`:

| Known Collatz Cycle in $\mathbb{Z}$ | $m$ | Phases $[(k_i, \ell_i)]$ | $K$ | $L$ | $2^{K+L} - 3^K$ | RHS | $y_0 + 1$ | $t_0 = 2^{k_0}(y_0+1)-1$ |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| Trivial $\mathbb{Z}^+$ fixed point | $1$ | $[(1, 1)]$ | $1$ | $1$ | $+1$ | $1$ | **$+1$** | $+1$ |
| Negative $\mathbb{Z}^-$ 1-cycle | $1$ | $[(2, 1)]$ | $2$ | $1$ | $-1$ | $1$ | **$-1$** | $-5$ |
| Negative $\mathbb{Z}^-$ 2-cycle | $2$ | $[(4, 1), (3, 3)]$ | $7$ | $4$ | $-139$ | $139$ | **$-1$** | $-17$ |
| Non-integer rational 2-cycle | $2$ | $[(2, 1), (1, 2)]$ | $3$ | $3$ | $+37$ | $17$ | $17/37$ | $31/37 \notin \mathbb{Z}$ |

*(The fourth negative cycle $t_0 = -1$ is the fixed point of $T(n) = (3n+1)/2$, corresponding to $y_0 + 1 = 0$, i.e., infinite upward run $k_0 = \infty$.)*

Observe that in every non-zero cycle in $\mathbb{Z}$, the RHS is an exact $\pm 1$-multiple of the denominator $2^{K + L} - 3^K$!

---

## 2. Unconditional Baker-Free Cycle Exclusions

Before invoking transcendental Diophantine approximation, the lattice and $2$-adic structure alone rules out large structural families of cycles unconditionally.

### Theorem 7.2 (Unconditional Baker-Free Cycle Exclusions)

*Lean 4 verification:* [`theorem_7_2_no_multiple_of_three_on_cycle`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean), [`theorem_7_2_no_even_repunit_on_cycle`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean), [`theorem_7_2_repunit_no_v2_eq_one`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean), [`theorem_7_2_odd_repunit_next_two_phases`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean), [`theorem_7_2_no_repunit_1cycle`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean), [`theorem_7_2_no_repunit_2cycle`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean)

1. **No multiple of $3$ on ANY cycle:** No odd positive integer divisible by $3$ lies on ANY periodic orbit of the odd Collatz map $C$. In particular, **no even repunit $2^{2j} - 1$ ($j \ge 1$) lies on ANY Collatz cycle of ANY length**.
2. **Odd repunit phase-start rigidity & $\mathrm{rk} = 1$ lock:** For every odd $k \ge 3$:
   - No integer $x$ satisfies $3x + 1 = 2(2^k - 1)$, so $2^k - 1$ can **never** appear mid-countdown (every preimage has $\nu_2(3x + 1) \ge 2$, meaning $2^k - 1$ can only appear as a phase-start local minimum!).
   - Starting at $t_0 = 2^k - 1$, the next two lattice phases are completely rigid:
     $$\ell_0 = 1, \qquad t_1 = P(2^k - 1) = \frac{3^k - 1}{2}, \qquad \mathrm{rk}(t_1) = 1 \text{ ALWAYS}, \qquad t_2 = P(t_1) = \mathrm{odd}\!\big(3^{k+1} - 1\big).$$
3. **No repunit 1-cycle (Baker-free):** For EVERY $k \ge 2$, $P(2^k - 1) \ne 2^k - 1$.
4. **No repunit 2-cycle (Baker-free):** For EVERY $k \ge 2$, $P(P(2^k - 1)) \ne 2^k - 1$.

**Proof.**
1. If $C^{(m)}(x) = x$ with $m \ge 1$, then $x = C(u)$ for $u = C^{(m-1)}(x)$, so $2^{\nu_2(3u+1)} x = 3u + 1 \equiv 1 \pmod 3$, hence $3 \nmid x$. Since $4^j - 1 \equiv 0 \pmod 3$, no even repunit can lie on any cycle.
2. Modulo $3$, $2(2^k - 1) = 2^{k+1} - 2 \equiv 2$ or $0 \pmod 3$ (never $1 \pmod 3$), ruling out $3x + 1 = 2(2^k - 1)$. For odd $k \ge 3$, $3^k \equiv 3 \pmod 8$, so $\nu_2(3^k - 1) = 1$ ($\ell_0 = 1$), $t_1 = (3^k - 1)/2$, and $t_1 + 1 = (3^k + 1)/2 \equiv 2 \pmod 4$, forcing $\mathrm{rk}(t_1) = \nu_2(t_1 + 1) = 1$ ALWAYS. The next phase collapse is $H_1 = 3 \cdot \frac{3^k + 1}{4} - 1 = \frac{3^{k+1} - 1}{4}$, whose odd part is $t_2 = \mathrm{odd}(3^{k+1} - 1)$.
3. If $P(2^k - 1) = 2^k - 1$, then $2^{\nu_2(3^k - 1)} (2^k - 1) = 3^k - 1$.
   - If $k \ge 3$ is odd, $\nu_2(3^k - 1) = 1$, forcing $2(2^k - 1) = 3^k - 1 \iff 2^{k+1} = 3^k + 1$, impossible since $2^{k+1} < 3^k$ for all $k \ge 3$.
   - If $k \ge 2$ is even, by LTE $\nu_2(3^k - 1) = \nu_2(k) + 2$, so $2^{\nu_2(k)+2} \le 4k$. Thus $2^{\nu_2(3^k-1)}(2^k - 1) < 4k \cdot 2^k < 3^k - 1$ for all $k \ge 10$ (`four_k_pow2_lt_pow3`), and $k \in \{2, 4, 6, 8\}$ fail directly (indeed even repunits are already excluded by Part (1)!).
4. For even $k$, Part (1) forbids $2^k - 1$ from lying on any cycle. For odd $k \ge 3$, Part (2) yields $P(P(2^k - 1)) = \mathrm{odd}(3^{k+1} - 1)$. Equating this to $2^k - 1$ forces $2^{\nu_2(3^{k+1}-1)}(2^k - 1) = 3^{k+1} - 1$. Because $k + 1$ is even, LTE gives $\nu_2(3^{k+1} - 1) = \nu_2(k + 1) + 2$, so $2^{\nu_2(k+1)+2} \le 4(k + 1)$, yielding $2^{\nu_2(3^{k+1}-1)}(2^k - 1) < 4(k + 1) 2^k < 3^{k+1} - 1$ for all $k \ge 7$ (`four_k1_pow2_lt_pow3_succ`), while $k = 3$ ($5 \ne 7$) and $k = 5$ ($91 \ne 31$) fail by inspection. $\square$

---

## 3. Pure-$\mathbb{N}$ Convergent-Determinant Exclusion of ALL 1-Cycles up to $k \le 15600$

From Theorem 7.1(3), a non-trivial 1-cycle with $k \ge 2$ and $\ell \ge 1$ satisfies

$$\big(2^{k + \ell} - 3^k\big)(y_0 + 1) = 2^\ell - 1.$$

Since $y_0 + 1 \ge 1$, any 1-cycle requires **both** $3^k < 2^{k + \ell}$ **and** the razor-thin Diophantine gap

$$0 < 2^{k + \ell} - 3^k \le 2^\ell - 1 < 2^\ell.$$

Rewriting $2^{k+\ell} - 2^\ell < 3^k$ gives $2^{k+\ell}(2^k - 1) < 2^k \cdot 3^k$, i.e.:

$$1 < \frac{2^{k + \ell}}{3^k} < \frac{2^k}{2^k - 1} = \frac{1}{1 - 2^{-k}}.$$

Therefore, $(k + \ell)/k$ must be an extraordinarily sharp upper rational approximation to $\log_2(3)$! Remarkable fact: **we can eliminate the ENTIRE finite range $2 \le k \le 15600$ in pure $\mathbb{N}$ arithmetic using just TWO continued-fraction convergents of $\log_2(3)$ and a 3-line Bernoulli lemma**, with zero floating-point arithmetic and zero real analysis.

Consider the consecutive convergents $p_9 / q_9$ and $p_{10} / q_{10}$ of $\log_2(3)$:

$$\frac{p_9}{q_9} = \frac{24727}{15601} > \log_2(3), \qquad \frac{p_{10}}{q_{10}} = \frac{50508}{31867} < \log_2(3),$$

whose determinant is **exactly $1$**:

$$p_9 q_{10} - p_{10} q_9 = 24727 \cdot 31867 - 50508 \cdot 15601 = 787{,}975{,}309 - 787{,}975{,}308 = 1.$$

### Theorem 7.3 (Unconditional Pure-$\mathbb{N}$ Exclusion of ALL Collatz 1-Cycles for $2 \le k \le 15600$)

*Lean 4 verification:* [`convergent_upper_p9_q9`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean), [`convergent_lower_p10_q10`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean), [`nat_bernoulli_double`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean), [`theorem_7_3_no_1cycle_up_to_15600`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean)

For EVERY $k, \ell, y \in \mathbb{N}$ with $2 \le k \le 15600$ and $\ell \ge 1$, **no 1-cycle exists**:

$$3^k < 2^{k + \ell} \implies 2^\ell \le 2^{k + \ell} - 3^k.$$

**Proof.**
- **Small range ($2 \le k \le 29$):** For $\ell \ge 48$, $3^k \le 3^{29} < 2^{48} \le 2^\ell$ and $2^{k+\ell} \ge 4 \cdot 2^\ell$, so $2^{k+\ell} - 3^k \ge 3 \cdot 2^\ell > 2^\ell$. The remaining $28 \times 48 = 1344$ pairs $(k, \ell)$ are verified directly by `decide` (`checkSmall1Cycle_all`).
- **Mid range ($30 \le k \le 15600$):** Suppose for contradiction that $3^k < 2^{k+\ell}$ and $2^{k+\ell} - 3^k < 2^\ell$.
  1. **Lower convergent comparison:** From $2^{50508} < 3^{31867}$ (`convergent_lower_p10_q10`, kernel-verified) and $3^k < 2^{k+\ell}$, raising to powers $k$ and $31867$ yields $2^{50508 k} < 3^{31867 k} < 2^{31867(k+\ell)}$, hence
     $$50508 k < 31867 (k + \ell) \implies 50508 k + 1 \le 31867 (k + \ell).$$
  2. **Determinant magic:** Set $n = q_9 q_{10} = 15601 \cdot 31867 = 497{,}157{,}067$. Multiplying $50508 k + 1 \le 31867(k + \ell)$ by $q_9 = 15601$ and using $50508 \cdot 15601 = 24727 \cdot 31867 - 1$ gives:
     $$24727 \cdot 31867 \cdot k - k + 15601 \le n(k + \ell).$$
     Because **$k \le 15600$**, we have $15601 - k \ge 1$, giving the **strict $+1$ exponent gap**:
     $$24727 \cdot 31867 \cdot k + 1 \le n(k + \ell).$$
  3. **Upper convergent amplification:** Using $3^{15601} < 2^{24727}$ (`convergent_upper_p9_q9`, kernel-verified), we get
     $$2 \cdot 3^{n k} = 2 \cdot \big(3^{15601}\big)^{31867 k} < 2 \cdot 2^{24727 \cdot 31867 \cdot k} = 2^{24727 \cdot 31867 \cdot k + 1} \le 2^{n(k + \ell)}.$$
  4. **Pure-$\mathbb{N}$ Bernoulli doubling bound:** By elementary induction (`nat_bernoulli_double`), for any $M, n \in \mathbb{N}$ with $2n < M + 1$, we have $(M + 1)^n < 2 M^n$. Taking $M = 2^k - 1$, since $k \ge 30$ we have
     $$2n = 994{,}314{,}134 < 1{,}073{,}741{,}824 = 2^{30} \le 2^k = M + 1,$$
     yielding $(2^k)^n < 2(2^k - 1)^n$.
  5. **Contradiction:** Raising $2^{k+\ell}(2^k - 1) < 2^k \cdot 3^k$ to the $n$-th power and chaining Steps 3 and 4 produces:
     $$2^{n(k + \ell)}(2^k - 1)^n < (2^k)^n \cdot 3^{nk} < 2(2^k - 1)^n \cdot 3^{nk} = (2^k - 1)^n \cdot \big(2 \cdot 3^{nk}\big) < (2^k - 1)^n \cdot 2^{n(k + \ell)},$$
     a strict contradiction! $\square$

> **Why $k = 15600$ is the exact sweet spot:** The cutoff $q_9 - 1 = 15600$ surpasses the Laurent–Mignotte–Nesterenko (1995) Corollary 2 crossover ($k \approx 11800$) with comfortable headroom while requiring Lean's kernel to evaluate only TWO exact integer comparisons ($3^{15601} < 2^{24727}$ and $2^{50508} < 3^{31867}$), which complete in under **1 second** with **zero axioms**!

---

## 4. Steiner's (1977) Global 1-Cycle Theorem

To close all $k > 15600$, we invoke the classical sharp lower bound for linear forms in two logarithms due to **Laurent, Mignotte, and Nesterenko (1995)** (*Formes linéaires en deux logarithmes et déterminants d'interpolation*, J. Number Theory 55, Corollary 2): for any $s, k \ge 1$ with $s \ln 2 > k \ln 3$,

$$s \ln 2 - k \ln 3 \;\ge\; \exp\!\Big(-24.34 \cdot \big(\max\{\ln b' + 0.14,\, 21\}\big)^2 \cdot \ln 2 \cdot \ln 3\Big), \qquad b' = \frac{s}{\ln 3} + \frac{k}{\ln 2}.$$

At $k = 15601$ (where $s \approx 24727$ and $\ln b' + 0.14 \approx 10.86 < 21$), the right-hand side exponent is $-24.34 \cdot 21^2 \cdot \ln 2 \cdot \ln 3 \approx -8174.1$, whereas $-(k - 1)\ln 2 \approx -10813.0 < -8174.1$. Since $(k - 1)\ln 2$ grows linearly in $k$ while $(\ln b')^2$ grows only polylogarithmically, we have for EVERY $k > 15600$ and $3^k < 2^s$:

$$\frac{2^s}{3^k} - 1 \;>\; s \ln 2 - k \ln 3 \;>\; 2^{-(k - 1)} \iff 3^k \;\le\; \big(2^s - 3^k\big) \cdot 2^{k - 1}.$$

In Lean 4, we formulate this published transcendental theorem as an explicit hypothesis proposition `LMN1995_LinearFormBound` (never declared as an `axiom`, preserving 100% axiom cleanliness).

### Theorem 7.4 (Steiner's 1977 Global 1-Cycle Theorem)

*Lean 4 verification:* [`theorem_7_4_steiner_global_1cycle`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean)

Assuming `LMN1995_LinearFormBound` for $k > 15600$, **the ONLY Collatz 1-cycle in $\mathbb{N}^+$ is the trivial fixed point $t_0 = 1$** ($k = 1, \ell = 1, y_0 = 0$).

**Proof.**
- For $k = 1$: Theorem 7.1(3) gives $(2^{\ell + 1} - 3)(y_0 + 1) = 2^\ell - 1$. Since $y_0 + 1 \ge 1$, $2^{\ell + 1} - 3 \le 2^\ell - 1 \implies 2^\ell \le 2 \implies \ell = 1$, forcing $y_0 = 0$ and $t_0 = 1$.
- For $2 \le k \le 15600$: Unconditionally excluded by **Theorem 7.3**.
- For $k > 15600$: If a 1-cycle existed, $2^{k+\ell} - 3^k < 2^\ell$. Applying `LMN1995_LinearFormBound` with $s = k + \ell$ gives:
  $$3^k \le (2^{k + \ell} - 3^k) \cdot 2^{k - 1} < 2^\ell \cdot 2^{k - 1} = \frac{1}{2} \cdot 2^{k + \ell}.$$
  Hence $2^{k+\ell} - 3^k > \frac{1}{2} \cdot 2^{k+\ell} = 2^\ell \cdot 2^{k - 1} \ge 2^\ell$, contradicting $2^{k + \ell} - 3^k < 2^\ell$! $\square$

---

## 5. Lattice $m$-Cycle Height Bounds & The Arbitrary-$m$ Divisibility Barrier

### Theorem 7.5 (Lattice Phase Height & Local-Minimum Growth Bounds)

*Lean 4 verification:* [`theorem_7_5_lattice_phase_height`](../lean/CollatzResearch/Doc07DualLatticeCycles.lean)

For every lattice phase $(k, \ell)$ mapping $t = 2^k(y + 1) - 1$ to $t'$:

1. **Height lower bound:** $2^k \le t + 1$ (an upward run of length $k$ requires $t \ge 2^k - 1$).
2. **Strict multiplicative upper bound:** $2^{k + \ell} t' < 3^k (t + 1)$.

**Proof.** Directly from $t + 1 = 2^k(y + 1) \ge 2^k$ and $2^{k+\ell} t' = 2^k(3^k(y + 1) - 1) < 3^k \cdot 2^k(y + 1) = 3^k(t + 1)$. $\square$

Multiplying Part (2) around an $m$-cycle $t_0 \to t_1 \to \dots \to t_m = t_0$ immediately recovers the classical **Steiner–Simons–de Weger product inequality**:

$$1 < \frac{2^{K + L}}{3^K} < \prod_{i=0}^{m-1} \left(1 + \frac{1}{t_i}\right) \le \left(1 + \frac{1}{t_{\min}}\right)^m \implies 0 < (K + L)\ln 2 - K \ln 3 < \frac{m}{t_{\min}}.$$

*(More tightly, every odd step $n_j \mapsto (3n_j + 1)/2$ contributes a factor $1 + \frac{1}{3 n_j}$, giving $(K + L)\ln 2 - K \ln 3 < \frac{K}{3 t_{\min}}$.)*

### Why Baker's Method Stops at Bounded $m$ (The Arbitrary-$m$ Divisibility Barrier)

For any **fixed** number of local minima $m$ (e.g., $m = 1$ by Steiner 1977; $m \le 68$ by Simons–de Weger 2005; $m \le 91$ by Hercher 2023), we have $m \ll K$, or $t_{\min} > 2^{68}$ from Barina's computational verification (2020/2025, now $> 2^{71}$), which forces $K$ into a finite Baker–LMN window that can be eliminated using continued-fraction convergents and LLL lattice reduction.

However, when **$m$ is allowed to grow proportionally to $K$** (the generic case of a hypothetical large cycle where $k_i \approx 1, 2$ and $m \approx K / 2$):

1. **Linear forms in logarithms cannot compete:** Any lower bound of Baker/LMN type satisfies $(K + L)\ln 2 - K \ln 3 \ge K^{-C}$ (or even assuming the $abc$ conjecture, $\gg K^{-(1+\varepsilon)}$), whereas the cycle inequality only requires $(K + L)\ln 2 - K \ln 3 < \frac{K}{3 t_{\min}}$. As soon as $t_{\min} \ll K^{C + 1}$, the Baker inequality is trivially satisfied and gives **zero contradiction**!
2. **The true obstruction is exact divisibility:** In Theorem 7.1(2), the Dual Lattice $m$-Cycle Equation requires the exact integer divisibility:
   $$\big(2^{K + L} - 3^K\big) \;\Big|\; \sum_{i=0}^{m-1} 3^{K - K_{i+1}} 2^{S_i + k_i - k_0}\big(2^{\ell_i} - 1\big).$$
   Heuristically, the number of parity vectors with $K$ odd steps and $S = K + L \approx K \log_2 3$ total steps is $\binom{S - 1}{K - 1} \approx 2^{S H(1/\log_2 3)} \approx 2^{1.500 K}$, whereas the denominator satisfies $2^S - 3^K \asymp 2^{S} \approx 2^{1.585 K}$. Thus the expected number of integer cycles of length $K$ decays exponentially like
   $$\frac{\binom{S - 1}{K - 1}}{2^S - 3^K} \;\approx\; 2^{-0.085 K} \;\longrightarrow\; 0.$$
3. **The Sign & Constant Sensitivity Test:** Any genuine proof that the divisibility $(2^{K+L} - 3^K) \mid \mathrm{RHS}$ has no non-trivial solutions for arbitrary $m$ **MUST be sensitive to the exact constant $+1$ in $3x + 1$ and the sign $x > 0$**:
   - Flipping $x \mapsto -x$ (equivalently $3x - 1$ in $\mathbb{Z}^+$) admits **three** non-trivial cycles ($t_0 = -1, -5, -17$, with $m = 1, 2$);
   - Changing $+1$ to $+5$ ($3x + 5$ in $\mathbb{Z}^+$) admits non-trivial cycles ($1 \to 1$, $5 \to 5$, $19 \to 31 \to 49 \to 76 \to 38 \to 19$, and $23 \to 37 \to 58 \to 29 \to 46 \to 23$).

   Any purely asymptotic, order-of-magnitude, or sign-blind argument cannot separate $3x + 1$ on $\mathbb{Z}^+$ from $3x - 1$ or $3x + 5$ — explaining precisely why proving non-existence of arbitrary-$m$ cycles remains a deep open problem in number theory.
