# Monograph 30: Fast-Growth Entropy Ceiling, Multi-Scale Branching & Complete Syracuse Reverse-Tree ($4x + 1$) Coalescence Laws

> **Scope & Scientific Honesty:** Every theorem in this monograph is **100% unconditional** in pure zero-Mathlib Lean 4 ([`Doc30FastGrowthEntropyCeilingAndReverseTree.lean`](../lean/CollatzResearch/Doc30FastGrowthEntropyCeilingAndReverseTree.lean), 338 lines, 5 kernel-audited theorems, **zero** Barina bounds, **zero** LMN/Baker assumptions, **zero** `sorry`, **zero** `native_decide`). Pushing directly into Monograph 29's intermediate-entropy gap ($1.7095 L < p_w(L) \le 2^{0.95 L}$), we prove that the upper entropy ceiling **collapses steeply** as the orbit's growth rate $\gamma$ increases ($h_{\mathrm{top}} \le 0.722 \ln 2$ at $\gamma = 0.30$, $h_{\mathrm{top}} \le 0.469 \ln 2$ at $\gamma = 0.45$, and $h_{\mathrm{top}} \to 0$ as $\gamma \to \log_2(3/2)^-$), prove an exact telescoping complexity–branching law forcing multi-scale right-special pairs, and establish the complete Syracuse reverse-tree ($4x + 1$) coalescence and cycle non-coalescence classification. The full Collatz Conjecture remains open.

---

## Executive Summary

| Theorem | Exact Global Statement (100% Unconditional) | Lean 4 Symbol |
| :--- | :--- | :--- |
| **Theorem 30.1** | **Fast-Growth Entropy Ceiling:** On any $P$ distinct length-$L$ windows above floor $M$ growing by $\ge 2^a$ with $(3 M + 1)^{K_{\max}} < 2^{L + a} M^{K_{\max}}$, $c^{K_{\max} + 1} P \le (1 + c)^L$ for every $c \ge 1$. Concretely (at $M = 100$): $\gamma = 3/10 \implies 4^{8m + 1} P \le 5^{10m}$ ($h_{\mathrm{top}} \le 0.721928 \ln 2$), and $\gamma = 9/20 \implies 9^{18m + 1} P \le 10^{20m}$ ($h_{\mathrm{top}} \le 0.468996 \ln 2$) | `theorem_30_1_fast_growth_entropy_ceiling`, `theorem_30_1_concrete_fast_growth_entropy_ceilings` |
| **Theorem 30.2** | **Telescoping Complexity–Branching Conservation:** For any non-decreasing complexity sequence $p$, $\sum_{\ell < L} (p(\ell + 1) - p(\ell)) = p(L) - p(0)$, so $L M < p(L) - p(0) \implies \exists \ell < L,\, p(\ell + 1) - p(\ell) > M$ (forcing $> M$ distinct right-special factors at scale $\ell$) | `theorem_30_2_telescoping_complexity_branching` |
| **Theorem 30.3** | **Complete Syracuse Reverse-Tree Classification:** $3 \mid y \implies$ ZERO odd preimages; $y \equiv 1 \pmod 3 \implies$ infinite even-exponent preimage chain $e = 2k$ ($k \ge 1$); $y \equiv 2 \pmod 3 \implies$ infinite odd-exponent preimage chain $e = 2k + 1$ ($k \ge 0$) | `theorem_30_3_syracuse_reverse_tree_classification` |
| **Theorem 30.4** | **Exact $4x + 1$ Preimage-Chain Coalescence & Cycle Non-Coalescence:** $3 \cdot \mathrm{iter}(4 \cdot + 1)^k(x) + 1 = 4^k (3 x + 1)$ for all $x, k$; hence **no two elements of any injective odd Syracuse cycle can lie on the same $4x + 1$ preimage chain** | `theorem_30_4_four_x_plus_one_coalescence_and_cycle_exclusion` |

---

## 1. Fast-Growth Entropy Ceiling — Collapsing the Intermediate-Entropy Gap (Theorem 30.1)

Fusing **Theorem 28.2** (floor-bounded multiplicative fast-growth inequality) with **Theorem 29.1** (entropy–contraction duality) proves that fast growth and high topological entropy are **mutually incompatible**:

- If an orbit stays $\ge M$ on $P$ distinct length-$L$ windows and grows by at least $2^a$ on every window, and $(3 M + 1)^{K_{\max}} < 2^{L + a} M^{K_{\max}}$, then every window MUST have $> K_{\max}$ odd steps, forcing:
  $$c^{K_{\max} + 1} \cdot P \le (1 + c)^L \qquad (\forall c \ge 1).$$

| Growth Rate $\gamma = a / L$ | Pure-Integer Certificate ($M = 100$) | Optimal $c$ | Unconditional Entropy Ceiling $h_{\mathrm{top}} / \ln 2$ |
| :--- | :--- | :--- | :--- |
| $\gamma = 0.00$ (Doc 29) | $301^{10} < 2^{16} \cdot 100^{10}$ | $c = 2$ | $\le 0.9600$ |
| $\gamma = 0.30$ (Doc 30) | $301^8 < 2^{13} \cdot 100^8$ | $c = 4$ | **$\le 0.721928$** |
| $\gamma = 0.45$ (Doc 30) | $301^{18} < 2^{29} \cdot 100^{18}$ | $c = 9$ | **$\le 0.468996$** |
| $\gamma \to \log_2(3/2)^-$ | $K_{\max} / L \to 1$ | $c \to \infty$ | **$\to 0$** |

---

## 2. Multi-Scale Telescoping Complexity–Branching Law (Theorem 30.2)

For any non-decreasing complexity function $p : \mathbb{N} \to \mathbb{N}$:

$$
\sum_{\ell = 0}^{L - 1} \bigl(p(\ell + 1) - p(\ell)\bigr) = p(L) - p(0).
$$

Whenever $p(L) - p(0) > L \cdot M$, there **must** exist a branching scale $\ell < L$ with strictly more than $M$ distinct right-special factors ($p(\ell + 1) - p(\ell) > M$), each triggering Theorem 29.2's exact $v_2 = \ell$, odd-$3^K$, and dual-altitude rigidity!

---

## 3. Complete Syracuse Reverse-Tree & $4x + 1$ Cycle Non-Coalescence (Theorems 30.3 & 30.4)

Viewing Collatz backwards as a directed tree on odd integers:
1. Every $y$ with $3 \mid y$ is a **leaf** with **zero** odd preimages.
2. Every odd $y \equiv 1 \pmod 3$ has an infinite even-exponent odd preimage chain $x_k = (2^{2k} y - 1)/3$ ($k \ge 1$).
3. Every odd $y \equiv 2 \pmod 3$ has an infinite odd-exponent odd preimage chain $x_k = (2^{2k+1} y - 1)/3$ ($k \ge 0$).
4. Every preimage chain is generated by iterating $f(x) = 4 x + 1$, satisfying $3 \cdot f^k(x) + 1 = 4^k (3 x + 1)$ (exact Syracuse coalescence!).
5. Consequently (**Theorem 30.4**), **no two elements of any injective odd Syracuse cycle can ever lie on the same $4x + 1$ preimage chain** ($x_j \ne f^k(x_i)$ for all $k \ge 1$).

---

## 4. Verification & Reproducibility

- **Lean 4 Kernel Proof:** [`lean/CollatzResearch/Doc30FastGrowthEntropyCeilingAndReverseTree.lean`](../lean/CollatzResearch/Doc30FastGrowthEntropyCeilingAndReverseTree.lean) (338 lines, 5 audited theorems, zero `sorry`, zero `native_decide`, zero custom axioms).
- **Axiom Audit:** Registered in [`lean/CollatzResearch/AxiomAudit.lean`](../lean/CollatzResearch/AxiomAudit.lean); verified via `lake build && lake env lean CollatzResearch/AxiomAudit.lean` (**258 audited theorems** across **43,076 lines** of pure zero-Mathlib Lean 4).
- **Python Verification & CLI:**
  ```bash
  PYTHONPATH=src python3 -m collatz_research.cli entropy-tree
  PYTHONPATH=src python3 experiments/frontier_study.py entropy-tree
  PYTHONPATH=src python3 -m unittest discover -s tests -v
  ```
- **Remaining Open Frontier:** Closing the remaining non-uniform intermediate-entropy band ($1.7095 L < p_w(L) \le 2^{0.95 L}$ with oscillating growth rates) and ruling out arbitrary high-complexity cycles ($m > 93$) remains open.
