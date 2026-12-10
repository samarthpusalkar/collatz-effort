# Monograph 29: Information-Theoretic Entropy–Contraction Duality, De Bruijn Right-Special Rigidity & High-Complexity Orbit Barriers

> **Scope & Scientific Honesty:** Every theorem in this monograph is **100% unconditional** in pure zero-Mathlib Lean 4 ([`Doc29EntropyContractionAndDeBruijnRigidity.lean`](../lean/CollatzResearch/Doc29EntropyContractionAndDeBruijnRigidity.lean), 676 lines, 5 kernel-audited theorems, **zero** Barina bounds, **zero** LMN/Baker assumptions, **zero** `sorry`, **zero** `native_decide`). Drawing directly from **Information Theory**, **De Bruijn Graph Theory**, and **Ergodic / Sliding-Window Conservation**, we attack the **high-complexity** regime ($p_w(L) > 2.7095 L$ for cycles; $p_w(L) > 1.7095 L$ for divergent orbits) WITHOUT assuming any upper bound on factor complexity: proving that **high topological entropy ($> 0.960 \ln 2$) forces concrete strict descent windows**, that **every complexity increase $p_w(L + 1) > p_w(L)$ forces an exact $v_2 = L$ / odd-$3^K$ right-special collision pair with dual altitude floors $\ge 2^L$ and $\ge 3^K$**, and exact Birkhoff sliding-window conservation on arbitrary periodic words. Ruling out intermediate-entropy high-complexity orbits ($1.7095 L < p_w(L) \le 2^{0.95 L}$ with global divergence or arbitrary cycle closure) remains open.

---

## Executive Summary

| Theorem | Exact Global Statement (100% Unconditional) | Lean 4 Symbol |
| :--- | :--- | :--- |
| **Theorem 29.1** | **Information-Theoretic Entropy–Contraction Duality:** If an orbit exhibits $P$ distinct length-$L$ parity factors with $(1 + c)^L < c^{K_0} P$ ($c \ge 1$), then some length-$L$ window MUST have $< K_0$ odd steps. Using $301^{10} < 2^{16} \cdot 100^{10}$, any orbit above floor $M \ge 100$ with $3^{16m} < 2^{10m + 1} P$ (topological entropy $> 0.960 \ln 2$) MUST contain a **strictly descending** length-$16m$ window ($x_{s + 16m} < x_s$) | `theorem_29_1_entropy_contraction_duality`, `theorem_29_1_concrete_high_entropy_descent` |
| **Theorem 29.2** | **De Bruijn Right-Special Factor Exact $2$-Adic & $3$-Adic Rigidity:** Whenever two orbit states $a, b$ share the same length-$L$ parity word and diverge at step $L$: $v_2(|b - a|) = L$ **EXACTLY** ($2^L \mid |b - a|$ and $2^{L+1} \nmid |b - a|$), $3^K \mid |T^L b - T^L a|$ with $|T^L b - T^L a|$ **ODD**, and dual altitude floors $\max(a, b) \ge 2^L$ and $\max(T^L a, T^L b) \ge 3^K$ | `theorem_29_2_right_special_exact_2adic_3adic_rigidity` |
| **Theorem 29.3** | **Exact Sliding-Window Birkhoff Conservation:** On every $S$-periodic binary word (cycle of period $S$, total odd count $K$) and every length $L$, $\sum_{s < S} \mathrm{win}_L(s) = L \cdot K$, unconditionally forcing both a window with $\le \lfloor L K / S \rfloor$ and a window with $\ge \lceil L K / S \rceil$ odd steps | `theorem_29_3_sliding_window_odd_sum_conservation` |
| **Theorem 29.4** | **De Bruijn Branching Forces Right-Special Rigidity:** Whenever $p_w(L + 1) > p_w(L)$ (strict complexity growth at length $L$), Pigeonhole produces a right-special pair $(x_{s_0}, x_{s_1})$ satisfying all exact $v_2 = L$, odd-$3^K$, and dual-altitude rigidity laws of Theorem 29.2 | `theorem_29_4_branching_forces_right_special_rigidity` |

---

## 1. Information-Theoretic Entropy–Contraction Duality (Theorem 29.1)

In Monographs 23–28, **low** symbolic complexity was ruled out by $2$-adic collision rigidity. Here we reverse the Pigeonhole Principle using **Information Theory** to attack **high** symbolic complexity directly!

### Theorem 29.1(a): High Complexity Forces Low-Weight Windows

Suppose an orbit exhibits $P$ pairwise distinct length-$L$ binary parity factors (`orbitParityMask`), and for some integer $c \ge 1$ and threshold $K_0$:

$$
(1 + c)^L < c^{K_0} \cdot P.
$$

If every one of those $P$ distinct length-$L$ factors had Hamming weight $\ge K_0$, then summing $c^{\mathrm{popcount}(m)}$ over those $P$ distinct bitmasks in $\{0, \dots, 2^L - 1\}$ would give:

$$
c^{K_0} \cdot P \le \sum_{j=0}^{P-1} c^{\mathrm{popcount}(f(j))} \le \sum_{m=0}^{2^L - 1} c^{\mathrm{popcount}(m)} = (1 + c)^L,
$$

contradicting $(1 + c)^L < c^{K_0} \cdot P$. Therefore, **there MUST exist $j < P$ whose length-$L$ window has strictly fewer than $K_0$ odd steps!**

### Theorem 29.1(b): Concrete High-Entropy Strict Descent ($h_{\mathrm{top}} > 0.960 \ln 2$)

Setting $c = 2$, $L = 16m$, $K_0 = 10m + 1$ (so forced odd count $K \le 10m$), and combining with Theorem 28.2's floor-bounded multiplicative inequality at $M = 100$ using the pure-integer certificate

$$
301^{10} < 2^{16} \cdot 100^{10},
$$

**every** orbit staying $\ge 100$ on its length-$16m$ windows with $3^{16m} < 2^{10m + 1} P$ (topological entropy $> \frac{16 \log_2 3 - 10}{16} \ln 2 \approx 0.960 \ln 2$) **MUST hit a strictly descending window $x_{s + 16m} < x_s$!**

---

## 2. De Bruijn Right-Special Factor Rigidity & Branching (Theorems 29.2 & 29.4)

In the binary De Bruijn graph $B(2, L)$, a factor $u \in \{0, 1\}^L$ is **right-special** if both $u 0$ and $u 1$ occur in the orbit's parity word—i.e., two orbit states $a, b$ share the exact same length-$L$ parity word and diverge at step $L$ ($T_{\mathrm{short}}^L(a) \not\equiv T_{\mathrm{short}}^L(b) \pmod 2$).

By **Theorem 29.2 (`theorem_29_2_right_special_exact_2adic_3adic_rigidity`)**, every right-special pair $(a, b)$ satisfies:
1. **Exact $2$-adic valuation:** $v_2(|b - a|) = L$ **exactly** ($2^L \mid |b - a|$ AND $2^{L+1} \nmid |b - a|$).
2. **Exact $3$-adic & parity amplification:** $3^K \mid |T^L b - T^L a|$ AND $|T^L b - T^L a| \equiv 1 \pmod 2$ ($K = \mathrm{shortOddCount}(a, L)$).
3. **Exact Dual Altitude Floors:**
   $$\max(a, b) \ge 2^L \qquad\text{AND}\qquad \max(T^L a, T^L b) \ge 3^K.$$

By **Theorem 29.4 (`theorem_29_4_branching_forces_right_special_rigidity`)**, **every** complexity increase $p_w(L + 1) > p_w(L)$ immediately forces such a right-special pair $(x_{s_0}, x_{s_1})$ via Pigeonhole! Notice that whenever $K > L / \log_2 3 \approx 0.6309 L$ (the divergent/cycle regime), the $3$-adic altitude floor $3^K$ strictly exceeds the $2$-adic floor $2^L$ (e.g., at $K = 0.9 L$, $3^K \approx 2^{1.426 L} \gg 2^L$).

---

## 3. Exact Sliding-Window Birkhoff Conservation (Theorem 29.3)

On **every** $S$-periodic binary sequence $w$ (such as ANY arbitrary high-complexity Collatz cycle of period $S$ and total odd count $K$) and **every** window length $L \in \mathbb{N}$:

$$
\sum_{s=0}^{S-1} \sum_{t=0}^{L-1} w(s + t) = L \cdot K.
$$

Hence there **must** exist both a window with $\le \lfloor L K / S \rfloor$ odd steps and a window with $\ge \lceil L K / S \rceil$ odd steps—holding unconditionally with **zero** complexity assumptions!

---

## 4. Verification & Reproducibility

- **Lean 4 Kernel Proof:** [`lean/CollatzResearch/Doc29EntropyContractionAndDeBruijnRigidity.lean`](../lean/CollatzResearch/Doc29EntropyContractionAndDeBruijnRigidity.lean) (676 lines, 5 audited theorems, zero `sorry`, zero `native_decide`, zero custom axioms).
- **Axiom Audit:** Registered in [`lean/CollatzResearch/AxiomAudit.lean`](../lean/CollatzResearch/AxiomAudit.lean); verified via `lake build && lake env lean CollatzResearch/AxiomAudit.lean` (**253 audited theorems** across **42,732 lines** of pure zero-Mathlib Lean 4).
- **Python Verification & CLI:**
  ```bash
  PYTHONPATH=src python3 -m collatz_research.cli entropy-debruijn
  PYTHONPATH=src python3 experiments/frontier_study.py entropy-debruijn
  PYTHONPATH=src python3 -m unittest discover -s tests -v
  ```
- **The Exact Two-Sided Complexity Squeeze (Remaining Open Gap):**
  - **Low complexity** ($p_w(L) \le 1.7095 L$ for divergent orbits; $p_w(L) \le 2.7095 L$ for cycles) is ruled out by $2$-adic collision rigidity (Monographs 23, 24, 26, 27).
  - **Ultra-high entropy** ($h_{\mathrm{top}} > 0.960 \ln 2$) forces concrete strict descent windows $x_{s + 16m} < x_s$ at every scale $16m$ (Theorem 29.1).
  - **Remaining open gap:** Eliminating intermediate-entropy high-complexity orbits ($1.7095 L < p_w(L) \le 2^{0.95 L}$) from escaping to $\infty$ or closing into an arbitrary-$m$ cycle ($m > 93$).
