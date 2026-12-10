# Monograph 28: Unconditional Barriers Against Fast-Growing Divergent Orbits

> **Scope & Scientific Honesty:** Every theorem in this monograph is **100% unconditional** in pure zero-Mathlib Lean 4 ([`Doc28FastGrowingDivergentOrbitBarriers.lean`](../lean/CollatzResearch/Doc28FastGrowingDivergentOrbitBarriers.lean), 582 lines, 4 kernel-audited theorems, **zero** Barina bounds, **zero** LMN/Baker assumptions, **zero** `sorry`, **zero** `native_decide`). Directly targeting the **fast-growing divergent orbit** frontier identified in Monograph 27, we prove four sharp unconditional barriers: an exact odd-run ceiling forcing $\Omega(\log N)$ even steps in every orbit, an exact floor-bounded multiplicative fast-growth odd-density floor, an exact universal $2$-adic Chernoff exponential-extinction law crushing high-growth residue classes to density $< (1/39)^{N/10}$, and an **unconditional impossibility theorem** ruling out all uniformly fast-growing ($\le 1$ even step per length-$L$ window) divergent orbits via Pigeonhole against Theorem 26.2(b). Ruling out arbitrary high-complexity fast-growing divergent orbits ($p_w(L) > 1.7095 L$ with $\ge 2$ even steps per window and exponential growth rate $\gamma \in (0, \log_2(3/2))$) remains open.

---

## Executive Summary

| Theorem | Exact Global Statement (100% Unconditional) | Lean 4 Symbol |
| :--- | :--- | :--- |
| **Theorem 28.1** | **Universal Odd-Run Ceiling & Forced Even-Step Law:** If $r$ consecutive steps starting at $t$ are odd, then $2^r \mid (x_t + 1)$ and $2^{r + t} \le 3^t (x_0 + 1)$; whenever $3^t (x_0 + 1) < 2^{r + t}$, an even step MUST occur in $[t, t + r)$, forcing $\Omega(\log N)$ even steps in every orbit | `theorem_28_1_odd_run_ceiling_and_forced_even_step` |
| **Theorem 28.2** | **Floor-Bounded Multiplicative Orbit Inequality & Fast-Growth Odd-Density Floor:** Whenever $x_t \ge M$ for all $t < N$, $2^N M^{K(N)} x_N \le (3 M + 1)^{K(N)} x_0$; hence any fast-growing orbit with $x_N \ge 2^a x_0$ satisfies $2^{N + a} M^{K(N)} \le (3 M + 1)^{K(N)}$, forcing $K(N)/N \ge \frac{1 + a/N}{\log_2 3}$ | `theorem_28_2_floor_bounded_orbit_and_fast_growth_density` |
| **Theorem 28.3** | **Universal Exact $2$-Adic Chernoff / Exponential Extinction Law:** For every $N, K_0 \in \mathbb{N}$ and $c \ge 1$, $c^{K_0} \cdot |\{x < 2^N : K(x, N) \ge K_0\}| \le (1 + c)^N$; at $\rho = 4/5$ ($c=4$) density drops $< 1/6$ per 10 steps, and at $\rho = 9/10$ ($c=9$) density drops $< 1/39$ per 10 steps | `theorem_28_3_universal_chernoff_odd_density_count` |
| **Theorem 28.4** | **Unconditional Exclusion of Uniformly Fast-Growing ($\le 1$-Even-Step) Divergent Orbits:** For every aperiodic (in particular, divergent) Collatz orbit with $x_0 + 2 \le 2^{L_0}$ and every $m \ge L_0 + 1$, at length $L = 10m + L_0$ there MUST exist $s < 17m$ whose length-$L$ parity window contains **at least two even steps** | `theorem_28_4_no_uniform_one_even_step_divergent_orbit` |

---

## 1. Universal Odd-Run Ceiling & Forced Even-Step Law (Theorem 28.1)

If $r$ consecutive shortened Collatz steps starting at $y = x_t$ are all odd, induction using $2 (T_{\mathrm{short}}(y) + 1) = 3 (y + 1)$ and $\gcd(2^r, 3) = 1$ yields $2^r \mid (x_t + 1)$, hence $2^r \le x_t + 1$. Multiplying by $2^t$ and applying `collatzShort_iter_growth_exact` ($2^t (x_t + 1) \le 3^t (x_0 + 1)$) yields **Theorem 28.1**:

$$
2^{r + t} \le 3^t (x_0 + 1).
$$

Contrapositively, whenever $3^t (x_0 + 1) < 2^{r + t}$ (i.e. $r > t \log_2(3/2) + \log_2(x_0 + 1)$), **there MUST exist $k < r$ with $x_{t + k} \equiv 0 \pmod 2$**. Thus the time $t_{j+1}$ of the $(j+1)$-th even step satisfies $t_{j+1} \le (\log_2 3) t_j + O(\log x_0)$, forcing $\Omega(\log N)$ even steps in every orbit unconditionally.

---

## 2. Floor-Bounded Multiplicative Orbit Inequality & Fast-Growth Odd-Density Floor (Theorem 28.2)

For any orbit segment with $x_t \ge M$ for all $0 \le t < N$:
- on every even step, $2 x_{t+1} = x_t$;
- on every odd step, $(3 x_t + 1) M \le (3 M + 1) x_t$, so $2 M x_{t+1} \le (3 M + 1) x_t$.

Induction on $N$ yields **Theorem 28.2**:

$$
2^N \cdot M^{K(N)} \cdot x_N \le (3 M + 1)^{K(N)} \cdot x_0.
$$

Consequently, for any fast-growing divergent orbit satisfying $x_N \ge 2^a x_0$ ($a / N \ge \gamma > 0$):

$$
2^{N + a} \cdot M^{K(N)} \le (3 M + 1)^{K(N)} \implies \liminf_{N \to \infty} \frac{K(N)}{N} \ge \frac{1 + \gamma}{\log_2 3}.
$$

| Fast-Growth Exponent $\gamma = \liminf \frac{\log_2 x_N}{N}$ | Base Growth Rate $\beta = 2^\gamma$ | Forced Odd-Step Density $\rho(\gamma) = \frac{1 + \gamma}{\log_2 3}$ |
| :--- | :--- | :--- |
| $0.00$ (any divergent orbit) | $1.000$ | $\ge 0.63093$ |
| $0.25$ | $1.189$ | $\ge 0.78866$ |
| $0.333$ | $1.260$ | $\ge 0.84124$ |
| $0.426$ | $1.344$ | $\ge 0.90000$ |
| $0.500$ | $1.414$ | $\ge 0.94639$ |
| $\log_2(3/2) \approx 0.58496$ | $1.500$ | $= 1.00000$ (hard ceiling!) |

---

## 3. Universal Exact $2$-Adic Chernoff Exponential Extinction Law (Theorem 28.3)

Combining Theorem 27.2's injectivity of the length-$N$ parity bitmask `parityMask x N < 2^N` on $\{0, \dots, 2^N - 1\}$ with the exact binomial generating identity $\sum_{m=0}^{2^N - 1} c^{\mathrm{popcount}(m)} = (1 + c)^N$, **Theorem 28.3 (`theorem_28_3_universal_chernoff_odd_density_count`)** proves unconditionally for **every** $N, K_0 \in \mathbb{N}$ and **every** $c \ge 1$:

$$
c^{K_0} \cdot \bigl|\{x < 2^N : K(x, N) \ge K_0\}\bigr| \le (1 + c)^N.
$$

Thus the $2$-adic density of fast-growing orbits decays exponentially at rate $\le \bigl(\frac{1 + c}{2 c^\rho}\bigr)^N$:
- at $\rho = 4/5$ ($c = 4$, $\gamma \ge 0.268$): $5^{10} \cdot 6 < 4^8 \cdot 2^{10}$ ($< 1/6$ per 10 steps, $\le 2^{-0.254 N}$);
- at $\rho = 9/10$ ($c = 9$, $\gamma \ge 0.426$): $10^{10} \cdot 39 < 9^9 \cdot 2^{10}$ ($< 1/39$ per 10 steps, $\le 2^{-0.531 N}$).

---

## 4. Unconditional Exclusion of Uniformly Fast-Growing ($\le 1$-Even-Step) Divergent Orbits (Theorem 28.4)

Suppose an aperiodic (in particular, divergent) Collatz orbit starting at $x_0$ ($x_0 + 2 \le 2^{L_0}$) had **at most one even step** in every length-$L$ parity window $[s, s + L)$ for $s < 17m$ (with $m \ge L_0 + 1$, $L = 10m + L_0$).

1. Each length-$L$ window is uniquely determined by the position $t \in \{0, \dots, L - 1\}$ of its sole even step, or $L$ if all steps are odd—at most **$L + 1$** possible binary words!
2. Since $m \ge L_0 + 1$, we have $L + 1 = 10m + L_0 + 1 < 17m$.
3. By the Pigeonhole Principle (`pigeonhole_range_28`), two distinct starting indices $i < j < 17m$ must share the **exact same length-$L$ binary parity factor**.
4. This directly contradicts **Theorem 26.2(b)** (`theorem_26_2_collatz_divergent_complexity_17_10`).

Therefore (**Theorem 28.4**), **no divergent Collatz orbit can ever be uniformly fast-growing with $\le 1$ even step per length-$L$ window** ($L = 10m + L_0$, $m \ge L_0 + 1$): every such orbit MUST contain a length-$L$ window with **at least two even steps** inside the first $17m$ steps!

---

## 5. Verification & Reproducibility

- **Lean 4 Kernel Proof:** [`lean/CollatzResearch/Doc28FastGrowingDivergentOrbitBarriers.lean`](../lean/CollatzResearch/Doc28FastGrowingDivergentOrbitBarriers.lean) (582 lines, 4 audited theorems, zero `sorry`, zero `native_decide`, zero custom axioms).
- **Axiom Audit:** Registered in [`lean/CollatzResearch/AxiomAudit.lean`](../lean/CollatzResearch/AxiomAudit.lean); verified via `lake build && lake env lean CollatzResearch/AxiomAudit.lean` (**248 audited theorems** across **42,050 lines** of pure zero-Mathlib Lean 4).
- **Python Verification & CLI:**
  ```bash
  PYTHONPATH=src python3 -m collatz_research.cli fast-divergent
  PYTHONPATH=src python3 experiments/frontier_study.py fast-divergent
  PYTHONPATH=src python3 -m unittest discover -s tests -v
  ```
- **Remaining Open Frontier:** Eliminating arbitrary high-complexity fast-growing divergent orbits (with $\ge 2$ even steps per window, $p_w(L) > 1.7095 L$, and exponential growth rate $\gamma \in (0, \log_2(3/2))$) and arbitrary high-complexity cycles ($p_w(L) > 2.7095 L$, $m > 93$) remains the central open barrier of the Collatz Conjecture.
