# 1. The Lattice Perspective & Grid Representations

> **Archival provenance:** This document faithfully transcribes, formalizes, and extends the author's original handwritten research notes from February 2020:
> - [`a-perspective-to-collatz-conjecture.pdf`](scans/a-perspective-to-collatz-conjecture.pdf) (4 handwritten pages)
> - [`grid-reference-for-collatz.pdf`](scans/grid-reference-for-collatz.pdf) (1 handwritten reference lattice table)

---

## 1. Motivation

Rather than iterating the Collatz map $n \mapsto n/2$ (even) and $n \mapsto 3n+1$ (odd) on the one-dimensional number line, we embed positive integers into a two-dimensional integer lattice where the shortened odd step $T(t) = (3t+1)/2$ acts as a simple affine coordinate translation. Remarkably, this 2020 geometric lattice construction turns out to be algebraically identical to the binary **Right-$k$ Countdown** developed independently in [Section 3](03-structural-dynamics.md) and the **Repunit Decay Theorem** in [Section 5](05-base-agnostic-wave-model.md).

---

## 2. The Lattice Mapping $g(x, -y)$

Consider the fourth-quadrant lattice indexed by column $x \in \mathbb{Z}_{\ge 0}$ (increasing to the right) and downward row index $y \in \mathbb{Z}_{\ge 0}$ (written $-y$ in Cartesian notation). Define the lattice valuation function:

$$g(x, -y) = 2^x (y + 1) - 1$$

### Theorem 1.1 (Lattice Coverage and Canonical Representation)

Let $t \in \mathbb{Z}_{\ge 0}$ be any non-negative integer, and let $m = \nu_2(t + 1)$ be the $2$-adic valuation of $t + 1$ (the highest power of $2$ dividing $t + 1$). Then:

1. For every integer $x$ with $0 \le x \le m$, there is a **unique** row index
   $$y = \frac{t + 1}{2^x} - 1 \in \mathbb{Z}_{\ge 0}$$
   such that $g(x, -y) = t$. Thus $t$ appears on the lattice exactly $m + 1$ times.
2. Column $x = 0$ contains all non-negative integers ($g(0, -y) = y$).
3. Every entry in columns $x \ge 1$ is **strictly odd** (since $2^x(y+1)$ is even and subtracting $1$ gives an odd integer).
4. At the **canonical (rightmost) coordinate** $x = m = \nu_2(t + 1)$, the quotient $(t+1)/2^m$ is odd, so the canonical row index $y = \frac{t+1}{2^m} - 1$ is **strictly even**.

**Proof.** Solving $2^x(y+1) - 1 = t$ yields $2^x(y+1) = t + 1$. Integer solutions $y \ge 0$ exist if and only if $2^x \mid (t+1)$, i.e., $0 \le x \le \nu_2(t+1) = m$, with unique solution $y = (t+1)/2^x - 1$. For $x = m$, $(t+1)/2^m$ is odd by maximality of $m$, making $y$ even. $\square$

---

## 3. Affine Motion Under the Shortened Odd Step

Let $T(t) = \frac{3t + 1}{2}$ denote the shortened Collatz step for odd $t$.

### Theorem 1.2 (Lattice Step Law)

For any lattice point $(x, -y)$ with $x \ge 1$ (so $t = g(x, -y)$ is odd), applying one shortened step $T(t) = \frac{3t+1}{2}$ maps $t$ to the lattice point:

$$T\big(g(x, -y)\big) = g\big(x - 1,\; -(3y + 2)\big)$$

Geometrically, each shortened odd step moves:
- **1 column to the left**: $x' = x - 1$, and
- **$2(y + 1)$ rows downward**: $y' = 3y + 2 = y + 2(y + 1)$.

**Proof.** Direct substitution:
$$3t + 1 = 3\big(2^x(y+1) - 1\big) + 1 = 3 \cdot 2^x(y+1) - 2$$
Dividing by $2$:
$$\frac{3t + 1}{2} = 3 \cdot 2^{x-1}(y+1) - 1 = 2^{x-1}\big((3y + 2) + 1\big) - 1 = g\big(x - 1,\; -(3y + 2)\big). \quad \square$$

> **Note on the handwritten grid margin:** The leftmost auxiliary column in [`grid-reference-for-collatz.pdf`](scans/grid-reference-for-collatz.pdf) lists the even numbers $2, 4, 6, 8, \dots, 54$ beside rows $y = 0, 1, 2, 3, \dots, 26$. Those values are precisely the row jump increments $\Delta y = 2(y+1)$.

---

## 4. Recursive Collapse to Column Zero

Define the coordinate operator $f(x, -y) = (x - 1, -(3y + 2))$ for $x \ge 1$, and let $H(x, -y)$ be the value reached upon iterating $f$ exactly $x$ times until column $x'' = 0$ is reached.

### Theorem 1.3 (Iterated Lattice Collapse)

For every lattice coordinate $(x, -y)$ with $x \ge 0$ and $y \ge 0$:

1. After $s$ shortened steps ($0 \le s \le x$), the iterate lies at
   $$f^{(s)}(x, -y) = \Big(x - s,\; -\big(3^s(y + 1) - 1\big)\Big), \qquad g\big(f^{(s)}(x, -y)\big) = 3^s \cdot 2^{x-s}(y + 1) - 1.$$
2. In particular, after exactly $x$ odd steps and $x$ even divisions ($2x$ standard Collatz steps), the trajectory reaches column $0$ at:
   $$H(x, -y) = g\Big(0,\; -\big(3^x(y + 1) - 1\big)\Big) = 3^x(y + 1) - 1.$$
3. **Parity law:** $H(x, -y) \equiv y \pmod 2$. In particular, at the canonical (rightmost) lattice coordinate $x = \nu_2(t + 1)$ of any odd integer $t$, $y$ is even, so $H(x, -y)$ is **always even** (guaranteeing at least one additional halving step immediately upon hitting column $0$).

**Proof.** By induction on $s$: at $s = 0$, $3^0(y+1) - 1 = y$. Assuming $y_s = 3^s(y+1) - 1$ at column $x - s \ge 1$, Theorem 1.2 gives $y_{s+1} = 3y_s + 2 = 3(3^s(y+1) - 1) + 2 = 3^{s+1}(y+1) - 1$ at column $x - s - 1$. Setting $s = x$ gives $H(x, -y) = 3^x(y+1) - 1$. Since $3^x$ is odd, $3^x(y+1) - 1 \equiv (y+1) - 1 = y \pmod 2$. $\square$

### Corollary 1.4 (Unification with Binary Structural Dynamics)

In binary representation, $\nu_2(t + 1)$ is exactly the count of trailing `1`-bits of $t$ — denoted $\operatorname{rk}(t)$ in [Section 3](03-structural-dynamics.md):

- Writing $t = 2^x(y+1) - 1$ at its canonical coordinate ($x = \operatorname{rk}(t)$, $y = 2q$ even) corresponds to binary decomposition $t = q \cdot 2^{x+1} + (2^x - 1)$.
- The $x - 1$ steps from column $x$ to column $1$ are literally the **Right-$k$ Countdown** (Theorem 3.1), and step $x$ hits column $0$ at the even integer $3^x(y+1) - 1$.
- Restricting to the top row $y = 0$ yields $g(x, 0) = 2^x - 1 \xrightarrow{2x \text{ steps}} 3^x - 1$, which is precisely the **Repunit Decay Theorem** (Theorem 5.1).

---

## 5. Digitized Reference Lattice Table

Below is the complete faithful digitization of the handwritten table in [`grid-reference-for-collatz.pdf`](scans/grid-reference-for-collatz.pdf) for rows $y = 0 \dots 26$ and columns $x = 0 \dots 7$, where cell $(x, y) = 2^x(y+1) - 1$ and the far-left column shows the jump offset $\Delta y = 2(y+1)$.

| $\Delta y = 2(y+1)$ | $y$ ($x=0$) | $x=1$ | $x=2$ | $x=3$ | $x=4$ | $x=5$ | $x=6$ | $x=7$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 0 | 1 | 3 | 7 | 15 | 31 | 63 | 127 |
| 4 | 1 | 3 | 7 | 15 | 31 | 63 | 127 | 255 |
| 6 | 2 | 5 | 11 | 23 | 47 | 95 | 191 | 383 |
| 8 | 3 | 7 | 15 | 31 | 63 | 127 | 255 | 511 |
| 10 | 4 | 9 | 19 | 39 | 79 | 159 | 319 | 639 |
| 12 | 5 | 11 | 23 | 47 | 95 | 191 | 383 | 767 |
| 14 | 6 | 13 | 27 | 55 | 111 | 223 | 447 | 895 |
| 16 | 7 | 15 | 31 | 63 | 127 | 255 | 511 | 1023 |
| 18 | 8 | 17 | 35 | 71 | 143 | 287 | 575 | 1151 |
| 20 | 9 | 19 | 39 | 79 | 159 | 319 | 639 | 1279 |
| 22 | 10 | 21 | 43 | 87 | 175 | 351 | 703 | 1407 |
| 24 | 11 | 23 | 47 | 95 | 191 | 383 | 767 | 1535 |
| 26 | 12 | 25 | 51 | 103 | 207 | 415 | 831 | 1663 |
| 28 | 13 | 27 | 55 | 111 | 223 | 447 | 895 | 1791 |
| 30 | 14 | 29 | 59 | 119 | 239 | 479 | 959 | 1919 |
| 32 | 15 | 31 | 63 | 127 | 255 | 511 | 1023 | 2047 |
| 34 | 16 | 33 | 67 | 135 | 271 | 543 | 1087 | 2175 |
| 36 | 17 | 35 | 71 | 143 | 287 | 575 | 1151 | 2303 |
| 38 | 18 | 37 | 75 | 151 | 303 | 607 | 1215 | 2431 |
| 40 | 19 | 39 | 79 | 159 | 319 | 639 | 1279 | 2559 |
| 42 | 20 | 41 | 83 | 167 | 335 | 671 | 1343 | 2687 |
| 44 | 21 | 43 | 87 | 175 | 351 | 703 | 1407 | 2815 |
| 46 | 22 | 45 | 91 | 183 | 367 | 735 | 1471 | 2943 |
| 48 | 23 | 47 | 95 | 191 | 383 | 767 | 1535 | 3071 |
| 50 | 24 | 49 | 99 | 199 | 399 | 799 | 1599 | 3199 |
| 52 | 25 | 51 | 103 | 207 | 415 | 831 | 1663 | 3327 |
| 54 | 26 | 53 | 107 | 215 | 431 | 863 | 1727 | 3455 |

> **Transcription errata corrected from scan:** In the handwritten scan, row $y = 3$, column $x = 8$ reads `623` (corrected to $4 \cdot 2^8 - 1 = 1023$), and row $y = 13$, column $x = 7$ shows an extraneous leading stroke `11791` (corrected to $14 \cdot 2^7 - 1 = 1791$).

**Worked example on the grid ($t = 7$):**
- $7 + 1 = 8 = 2^3$, so $7$ sits at $(3, 0), (2, -1), (1, -3), (0, -7)$.
- Starting from its canonical point $(x, -y) = (3, 0)$ (highlighted with $y=0$ even):
  $$(3, 0) \xrightarrow{T} (2, -2) \xrightarrow{T} (1, -8) \xrightarrow{T} (0, -26)$$
  tracing values $7 \to 11 \to 17 \to 26 = 3^3(0+1) - 1$.
- Since $26$ is even, halving immediately gives $13$, whose canonical coordinate is $(1, -6)$ ($13 = 2^1(6+1)-1$), giving $H(1, -6) = 3^1 \cdot 7 - 1 = 20 \to 10 \to 5$, and $5 = g(1, -2) \implies H(1, -2) = 8 \to 4 \to 2 \to 1$.

---

## 6. Companion Grid: The 2-Adic Odd-Part Matrix

A complementary two-dimensional state-space representation — originally developed for the interactive browser visualizer ([`visualizer/index.html`](../visualizer/index.html)) — partitions all positive integers $\mathbb{N}^+$ **bijectively** by odd part and $2$-adic valuation:

$$M(r, c) = (2r + 1) \cdot 2^c \qquad (r \ge 0,\; c \ge 0)$$

| Property | Lattice $g(x, -y) = 2^x(y+1) - 1$ | 2-Adic Matrix $M(r, c) = (2r+1)\cdot 2^c$ |
|---|---|---|
| Coverage of $\mathbb{N}^+$ | Multi-covering (multiplicity $\nu_2(t+1)+1$) | Exact bijection $\mathbb{N}^+ \leftrightarrow \mathbb{Z}_{\ge 0}^2$ |
| Meaning of column index | Trailing $1$-bit count ($x \le \nu_2(t+1) = \operatorname{rk}(t)$) | Trailing $0$-bit count ($c = \nu_2(n)$) |
| Effect of halving ($n/2$) | Jumps between rows/columns | Moves 1 cell left ($c \mapsto c - 1$) to column $0$ |
| Effect of odd step | Smooth diagonal walk $(x, y) \mapsto (x-1, 3y+2)$ | Jumps from $(r, 0)$ to some $(r', c')$ with $c' \ge 1$ |
| Primary insight | Linearizes the entire $\operatorname{rk}$ countdown phase | Isolates the accelerated odd-to-odd graph $C(n) = (3n+1)/2^{\nu_2(3n+1)}$ |

Both grids are implemented in [`src/collatz_research/lattice.py`](../src/collatz_research/lattice.py) and can be explored interactively side-by-side in [`visualizer/index.html`](../visualizer/index.html).
