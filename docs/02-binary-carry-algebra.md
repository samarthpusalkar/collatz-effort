# 2. Binary Block Expansion & Carry Algebra for $3x$

This document formalizes the local bitwise mechanics of multiplying a positive integer $x$ by $3$ in base $2$, decomposing $x$ into contiguous blocks of `1`-bits separated by gaps of `0`-bits and resolving inter-block carries into parallel Boolean operators.

---

## 1. Block–Gap Decomposition

Any positive integer $x$ can be written uniquely as a sum of maximal contiguous blocks of `1`-bits in binary. Indexing bit positions from $0$ (least significant bit, LSB) upward, let a block $G$ of length $n \ge 1$ starting at bit position $k \ge 0$ be written as the geometric difference:

$$G(k, n) = \sum_{i=k}^{k+n-1} 2^i = 2^{k+n} - 2^k$$

An odd integer $x$ decomposes from right to left (LSB to MSB) as:

$$x = \sum_{i=1}^{m} G(k_i, B_i), \qquad k_1 = 0, \qquad k_{i+1} = k_i + B_i + g_i$$

where $B_i \ge 1$ is the length of the $i$-th block and $g_i \ge 1$ is the number of `0`-bits separating block $i$ from block $i+1$.

**Example:** $x = 110001011_2$ has blocks $B = [2, 1, 2]$ (right-to-left) at starting positions $k = [0, 3, 7]$ with gaps $g = [1, 3]$.

---

## 2. Isolated Block Expansion Under $3x$

### Theorem 2.1 (Isolated Block Expansion)

Let $G = G(k, n) = 2^{k+n} - 2^k$ be an isolated block of $n$ ones starting at bit index $k$. Then:

1. **Singleton ($n = 1$):**
   $$3G = 3 \cdot 2^k = 2^{k+1} + 2^k \qquad (\text{bit string } \texttt{11} \text{ at positions } k+1, k).$$
   This is the **only** block length for which multiplication by $3$ increases the Hamming weight (popcount): $\omega(3G) = 2 > 1 = \omega(G)$, while expanding leftward by $1$ bit.
2. **Multi-bit block ($n \ge 2$):**
   $$3G = 2^{k+n+1} + \left(\sum_{j=2}^{n-1} 2^{k+j}\right) + 2^k \qquad (\text{bit string } \texttt{10}\underbrace{\texttt{1}\cdots\texttt{1}}_{n-2}\texttt{01}).$$
   For every $n \ge 2$, the Hamming weight is **strictly preserved** ($\omega(3G) = n = \omega(G)$), and the block expands leftward by exactly $2$ bits (occupying positions $k$ through $k+n+1$).

**Proof.** For $n \ge 2$:
$$3(2^{k+n} - 2^k) = 2^{k+n+1} + 2^{k+n} - 2^{k+1} - 2^k = 2^{k+n+1} + \big(2^{k+n} - 2^{k+2}\big) + 2^k = 2^{k+n+1} + \sum_{j=2}^{n-1} 2^{k+j} + 2^k.$$
Counting the active powers of $2$ gives $1 + (n - 2) + 1 = n$ ones spanning bits $k$ through $k + n + 1$. $\square$

| Block length $n$ | Binary $G$ | Binary $3G$ | $\omega(G)$ | $\omega(3G)$ | Bit-length change |
|---:|---|---|---:|---:|---:|
| $1$ | `1` | `11` | $1$ | $2$ | $+1$ |
| $2$ | `11` | `1001` | $2$ | $2$ | $+2$ |
| $3$ | `111` | `10101` | $3$ | $3$ | $+2$ |
| $4$ | `1111` | `101101` | $4$ | $4$ | $+2$ |
| $n \ge 2$ | `11...1` | `10` + `1`$\times(n-2)$ + `01` | $n$ | $n$ | $+2$ |

---

## 3. Inter-Block Collisions & First-Order Carries

Because $3G$ extends at most $2$ bits leftward past its original domain, adjacent blocks $G_R = G(k_R, n_R)$ (right) and $G_L = G(k_L, n_L)$ (left), separated by $g = k_L - (k_R + n_R) \ge 1$ zeros, can interact **only** across a single-zero gap ($g = 1$).

### Theorem 2.2 (First-Order Carry Criterion)

When computing $3x = \sum_i 3G_i$ by summing isolated block expansions, a **first-order carry** is generated between adjacent blocks $G_R$ and $G_L$ if and only if:

$$g = 1 \qquad \text{and} \qquad n_R \ge 2.$$

In that case, both $3G_R$ and $3G_L$ place a `1`-bit at position $k_L$:
- Their bitwise sum leaves `0` at position $k_L$ (canceling the leading `1` of $3G_R$ and trailing `1` of $3G_L$), and
- A carry bit `1` is injected at position $k_L + 1$.

**Proof.** The lowest set bit of $3G_L$ is always at $k_L$. The highest set bit of $3G_R$ is at:
- $k_R + n_R + 1$ when $n_R \ge 2$,
- $k_R + 1 = k_R + n_R$ when $n_R = 1$.

Since $k_L = k_R + n_R + g$ with $g \ge 1$, the two domains overlap if and only if $n_R \ge 2$ and $g = 1$, in which case their intersection is the single bit position $\{k_L\}$. $\square$

---

## 4. Carry Collisions & Second-Order Cascades

Once a first-order carry lands at position $k_L + 1$, its fate depends exclusively on the length $n_L$ of the receiving left block $G_L$:

### Theorem 2.3 (Second-Order Carry Collision)

Suppose a first-order carry arrives at position $k_L + 1$ of block $G_L = G(k_L, n_L)$:

1. **Absorption ($n_L \ge 2$):** By Theorem 2.1, bit $k_L + 1$ of $3G_L$ is `0`. The carry is absorbed cleanly ($0 + 1 = 1$), filling position $k_L + 1$ with **no further propagation**.
2. **Carry Collision ($n_L = 1$):** By Theorem 2.1, $3G_L = 11_2 \cdot 2^{k_L}$ has bit `1` at position $k_L + 1$. The first-order carry collides with it ($1 + 1 = 10_2$), setting bit $k_L + 1$ to `0` and emitting a **second-order carry** at position $k_L + 2$.

If $G_L$ (length $1$) is separated by another single zero from a block $G_{LL}$ further left, position $k_L + 2 = k_{LL}$ is the lowest bit of $3G_{LL}$ — so the second-order carry behaves identically to a first-order carry entering $G_{LL}$! Across a chain of alternating singletons separated by single zeros (`...0101011`), this collision cascades leftward until either a gap $\ge 2$ or a block of length $\ge 2$ absorbs it.

---

## 5. Parallel Bitwise Synthesis

Let the isolated block expansions of $x = \sum_{i=1}^m G_i$ be $E_i = 3G_i$. Because at most two $E_i$ can ever overlap at any bit position (Theorem 2.2), the pairwise carry structure decomposes cleanly into bitwise arrays:

$$\begin{aligned}
\text{partial\_sum} &= \bigoplus_{i=1}^{m} E_i \\
\text{carry} &= \left(\bigvee_{i < j} (E_i \land E_j)\right) \ll 1 = \left(\bigvee_{i=1}^{m-1} (E_i \land E_{i+1})\right) \ll 1 \\
\text{carry\_collision} &= \text{partial\_sum} \land \text{carry} \\
\text{second\_sum} &= (\text{partial\_sum} \lor \text{carry}) \oplus \text{carry\_collision} = \text{partial\_sum} \oplus \text{carry} \\
\text{second\_carry} &= (\text{carry} \land \text{carry\_collision}) \ll 1 = (\text{partial\_sum} \land \text{carry}) \ll 1 \\
3x &= \text{second\_sum} + \text{second\_carry}
\end{aligned}$$

Notice that `second_sum` and `second_carry` resolve both first-order carries and non-cascading second-order carries in purely parallel bitwise logic, while the final `+` resolves any cascading carry through consecutive `01` chains.

### Worked Example 1 (No Carry Collision)

Take $x = \texttt{0011011101111101}_2 = 14205$. Blocks from left to right: `11`, `111`, `11111`, `1` (all gaps $= 1$).

```text
  3 * (11 << 12)     = 1001000000000000
  3 * (111 << 8)     = 0001010100000000
  3 * (11111 << 2)   = 0000000101110100
  3 * (1 << 0)       = 0000000000000011
  -------------------------------------
  partial_sum (XOR)  = 1000010001110111
  carry (shifted)    = 0010001000000000   (from 111->11 and 11111->111)
  carry_collision    = 0000000000000000   (neither receiving block has length 1)
  final_sum (3x)     = 1010011001110111   (= 42615 = 3 * 14205)
```

### Worked Example 2 (Second-Order Carry Collision)

Take $x = \texttt{001011101}_2 = 93$. Blocks: `1`, `111`, `1` (all gaps $= 1$). Here `111` overflows into singleton `1` to its left:

```text
  partial_sum        = 010010111
  carry              = 010000000
  carry_collision    = 010000000   (singleton receiving block collides!)
  second_sum         = 000010111
  second_carry       = 100000000
  final_sum (3x)     = 100010111   (= 279 = 3 * 93)
```

This exact bitwise decomposition is implemented and verified against arbitrary integers in [`src/collatz_research/binary_algebra.py`](../src/collatz_research/binary_algebra.py).
