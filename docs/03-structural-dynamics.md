# 3. Binary Structural Dynamics Under the Odd Collatz Map

This document presents the core structural theorems governing how binary blocks and gaps evolve under the accelerated (odd-to-odd) Collatz map:

$$C(x) = \frac{3x + 1}{2^{\nu_2(3x+1)}}$$

where $x$ is an odd positive integer and $\nu_2(n)$ denotes its $2$-adic valuation (count of trailing zeros, $\operatorname{tz}$).

---

## 1. Notation

Write the binary decomposition of an odd integer $x$ from right to left (LSB to MSB) as:

$$x \sim B = [B_1, B_2, \dots, B_m], \qquad g = [g_1, g_2, \dots, g_{m-1}]$$

- **Rightmost block length:** $\operatorname{rk}(x) = B_1 = \nu_2(x + 1)$.
- **Leftmost block length:** $\operatorname{lk}(x) = B_m$.
- **Repunit of length $k$:** $R_k = 2^k - 1 = \underbrace{\texttt{11}\cdots\texttt{1}}_k$ (single block $B = [k]$, $g = []$).

---

## 2. Rightmost-Block ($\operatorname{rk}$) Dynamics

### Theorem 3.1 (The Right-$k$ Countdown)

Let $x$ be an odd integer with $\operatorname{rk}(x) = k \ge 2$. Then:

1. $\nu_2(3x + 1) = 1$ (exact division by $2$), and
2. $\operatorname{rk}(C(x)) = k - 1$.

**Proof.** Write $x = M \cdot 2^k + (2^k - 1)$ where $M \ge 0$ is **even** (bit $k$ of $x$ is `0`). Then:
$$3x + 1 = 3M \cdot 2^k + 3(2^k - 1) + 1 = (3M + 2) \cdot 2^k + 2(2^{k-1} - 1).$$
Since $k \ge 2$, $2^{k-1} - 1$ is odd, so factoring out $2$ leaves an odd quotient:
$$C(x) = (3M + 2) \cdot 2^{k-1} + (2^{k-1} - 1).$$
Thus $\nu_2(3x+1) = 1$. Moreover, because $M$ is even, $3M + 2$ is **even**, so bit $k - 1$ of $C(x)$ is `0` while bits $0, \dots, k - 2$ are all `1`. Hence $\operatorname{rk}(C(x)) = k - 1$. $\square$

**Corollary.** Every odd integer with $\operatorname{rk}(x) = k \ge 2$ undergoes exactly $k - 1$ consecutive growth steps ($\times 3/2$, adding $\approx \log_2(3/2) \approx 0.585$ bits per step) while counting down $\operatorname{rk}: k \to k-1 \to \dots \to 1$. This is the binary counterpart of the Lattice Step Law (Theorem 1.2).

---

### Theorem 3.2 (Alternating Annihilation)

Let $x = \underbrace{\texttt{10101}\cdots\texttt{01}}_{n \text{ ones}} = \sum_{i=0}^{n-1} 2^{2i} = \frac{2^{2n} - 1}{3}$ ($n \ge 1$). Then:

$$3x + 1 = 2^{2n} \implies \nu_2(3x+1) = 2n \quad \text{and} \quad C(x) = 1.$$

**Proof.** $3 \cdot \frac{2^{2n} - 1}{3} + 1 = 2^{2n}$. $\square$

---

### Theorem 3.3 (The $\operatorname{rk} = 1$ Division Law)

When $\operatorname{rk}(x) = 1$, the trailing-zero valuation $\nu_2(3x+1)$ is strictly determined by the local right-tail structure:

| Gap $g_1$ | Next block $B_2$ | Residue of $x \pmod{16}$ | $\nu_2(3x + 1)$ |
|---|---|---|---|
| $g_1 \ge 2$ | any | $x \equiv 1 \text{ or } 9 \pmod{16}$ (`...001`) | $= 2$ |
| $g_1 = 1$ | $B_2 \ge 2$ | $x \equiv 13 \pmod{16}$ (`...1101`) | $= 3$ |
| $g_1 = 1$ | $B_2 = 1$ | $x \equiv 5 \pmod{16}$ (`...0101`) | $\ge 4$ |

**Proof.** Since $\operatorname{rk}(x) = 1$, $x = 4M + 1$ (bits $1, 0$ are `01`), so $3x + 1 = 4(3M + 1)$ and $\nu_2(3x+1) = 2 + \nu_2(3M + 1)$:
- If $g_1 \ge 2$, bit $2$ of $x$ is `0`, so $M$ is even $\implies 3M + 1$ is odd $\implies \nu_2(3x+1) = 2$.
- If $g_1 = 1$ and $B_2 \ge 2$, bits $3,2,1,0$ are `1101`, so $x = 16q + 13 \implies 3x+1 = 48q + 40 = 8(6q + 5) \implies \nu_2(3x+1) = 3$.
- If $g_1 = 1$ and $B_2 = 1$, bits $3,2,1,0$ are `0101`, so $x = 16q + 5 \implies 3x+1 = 48q + 16 = 16(3q + 1) \implies \nu_2(3x+1) \ge 4$. Recursing on $q$ shows that an alternating tail of $j$ singletons (`...0101...01`) yields $\nu_2(3x+1) \ge 2j$. $\square$

---

### Theorem 3.4 (Pure Repunit First-Step Structure)

For $x = 2^k - 1$ ($k \ge 2$):

$$C(2^k - 1) = 3 \cdot 2^{k-1} - 1 = 2^k + (2^{k-1} - 1) = \texttt{10}\underbrace{\texttt{1}\cdots\texttt{1}}_{k-1}_2$$

with blocks $[k-1, 1]$, gap $[1]$, and $\operatorname{rk} = k - 1$.

**Proof.** $3(2^k - 1) + 1 = 3 \cdot 2^k - 2 = 2(3 \cdot 2^{k-1} - 1)$, so $\nu_2 = 1$ and $C(2^k-1) = 2^k + 2^{k-1} - 1$. $\square$

---

## 3. Repunit Equivalence, Pairing, and Preimages

### Theorem 3.5 (Repunit Convergence Equivalence)

The Collatz Conjecture is logically equivalent to the conjunction of:
1. Every odd integer $x > 1$ eventually reaches some repunit $2^m - 1$ ($m \ge 1$) under $C$, and
2. For every $k \ge 2$, the trajectory from $2^k - 1$ eventually reaches some strictly smaller repunit $2^m - 1$ with $m < k$.

**Proof.** If Collatz holds, every odd $x > 1$ reaches $1 = 2^1 - 1$, trivially satisfying (1) and (2). Conversely, (2) gives convergence of all repunits $2^k - 1 \to 1$ by strong induction on $k$, and (1) then forces every odd integer onto a repunit and hence to $1$. (Condition (1) alone does not preclude a nontrivial cycle or divergent orbit visiting repunits with $m \ge k$, so descent (2) is essential.) $\square$

---

### Theorem 3.6 (Repunit Odd–Even Pairing Theorem)

For every **odd** integer $k \ge 3$, the odd Collatz trajectories starting at $2^k - 1$ and $2^{k+1} - 1$ **coalesce identically at odd step $k + 1$**:

$$C^{(k+1)}(2^k - 1) = C^{(k+1)}(2^{k+1} - 1) = \frac{3^{k+1} - 1}{2^{\nu_2(3^{k+1} - 1)}}$$

Consequently, for every odd $k \ge 3$, the pair $(2^k - 1,\; 2^{k+1} - 1)$ has the **exact same odd-step stopping time**, the **exact same first subsequent repunit**, and identical orbits from step $k + 1$ onward.

**Proof.** By Theorem 1.3 (with $y = 0$), after $k$ shortened odd steps $2^k - 1$ reaches the even integer $3^k - 1$. Because $k$ is **odd**, $3^k \equiv 3 \pmod 4$, so $\nu_2(3^k - 1) = 1$, giving:
$$C^{(k)}(2^k - 1) = \frac{3^k - 1}{2}.$$
Applying one more odd Collatz step:
$$3 \cdot \frac{3^k - 1}{2} + 1 = \frac{3^{k+1} - 3 + 2}{2} = \frac{3^{k+1} - 1}{2}.$$
Dividing out all remaining factors of $2$ yields $C^{(k+1)}(2^k - 1) = (3^{k+1} - 1) / 2^{\nu_2(3^{k+1} - 1)}$.

Meanwhile, starting from $2^{k+1} - 1$, Theorem 1.3 reaches $3^{k+1} - 1$ after $k + 1$ shortened steps; stripping all factors of $2$ gives the exact same odd integer $C^{(k+1)}(2^{k+1} - 1) = (3^{k+1} - 1) / 2^{\nu_2(3^{k+1} - 1)}$. $\square$

> **Remark (why parity of $k$ matters):** Pairing holds for odd–even pairs $(3, 4), (5, 6), (7, 8), (9, 10), \dots$, NOT for even–odd pairs $(2j, 2j+1)$ in general (for instance, $2^8 - 1 = 255$ hits $1$ first, whereas $2^9 - 1 = 511$ hits $7$ first).

---

### Theorem 3.7 (Exact Preimage Characterization of Repunits)

Let $R_k = 2^k - 1$ ($k \ge 1$). The odd Collatz preimages $x$ satisfying $C(x) = R_k$ are completely characterized as follows:

1. **Even $k$:** $R_k$ has **no odd preimages** (since $3 \mid (2^k - 1)$, so $3x + 1 = (2^k - 1) 2^v$ has no integer solution).
2. **Odd $k \ge 1$:** $R_k$ has an infinite family of odd preimages indexed by **even** $v \ge 2$ (with $v \ge 4$ for $k = 1$ to exclude the fixed point $x = 1$):
   $$x_{k,v} = \frac{(2^k - 1) 2^v - 1}{3} = 2^{v+1} \cdot \frac{2^{k-1} - 1}{3} + \frac{2^v - 1}{3}.$$
   In binary, **every** preimage consists exclusively of singleton blocks (all $B_i = 1$):
   $$x_{k,v} = \underbrace{\texttt{1010}\cdots\texttt{01}}_{(k-1)/2 \text{ ones}} \;\texttt{00}\; \underbrace{\texttt{1010}\cdots\texttt{01}}_{v/2 \text{ ones}}$$
   (with a single gap of length $2$ joining two alternating singleton chains; when $k = 1$, the upper chain is empty and $x_{1,v} = (2^v - 1)/3$ is purely alternating).

**Proof.** $3x + 1 = (2^k - 1)2^v$ requires $(2^k - 1)2^v \equiv 1 \pmod 3$. If $k$ is even, $2^k - 1 \equiv 0 \pmod 3$ gives no solution. If $k$ is odd, $2^k - 1 \equiv 1 \pmod 3$, forcing $2^v \equiv 1 \pmod 3 \iff v$ is even. Rewriting the numerator:
$$(2^k - 1)2^v - 1 = 2^{k+v} - 2^{v+1} + 2^v - 1 = 2^{v+1}(2^{k-1} - 1) + (2^v - 1).$$
Since both $k - 1$ and $v$ are even, $(2^v - 1)/3 = \sum_{j=0}^{v/2 - 1} 2^{2j}$ occupies even bit positions $0, 2, \dots, v - 2$, while $2^{v+1}(2^{k-1}-1)/3 = \sum_{j=0}^{(k-1)/2 - 1} 2^{v + 1 + 2j}$ occupies odd bit positions $v+1, v+3, \dots, k+v-2$. Bits $v - 1$ and $v$ are both `0`, so the two sums are disjoint and separated by a gap of $2$ zeros, producing exclusively singleton blocks. $\square$

---

## 4. Isolated Leftmost-Block ($\operatorname{lk}$) Dynamics Under Pure $3^s$

When a block $G = 2^k - 1$ sits far to the left of the rightmost bit (shielded by a wide gap of zeros), it evolves under pure multiplication $T_s = 3^s(2^k - 1)$ until carries reach it from the right.

By Theorem 2.1, the first step fragments $2^k - 1$ ($k \ge 3$) into three blocks $[1, k-2, 1]$ with gaps $[1, 1]$. Tracking the rightmost trailing-ones run of this isolated sub-structure reveals an exact $2$-adic law:

### Theorem 3.8 (Complete 2-Adic Alternation of Pure Isolated Blocks)

For any integer $k \ge 2$ and any step $s \ge 1$, the trailing-ones run length $\operatorname{rk}\big(3^s(2^k - 1)\big)$ satisfies:

$$\operatorname{rk}\big(3^s(2^k - 1)\big) = \begin{cases}
1 & \text{if } s \text{ is odd}, \\[4pt]
\nu_2(m) + 3 & \text{if } s = 2m \text{ and } \nu_2(m) + 3 < k, \\[4pt]
k & \text{if } s = 2m \text{ and } \nu_2(m) + 3 > k, \\[4pt]
\ge k + 1 & \text{if } s = 2m \text{ and } \nu_2(m) + 3 = k.
\end{cases}$$

**Proof.** By definition,
$$\operatorname{rk}\big(3^s(2^k - 1)\big) = \nu_2\big(3^s(2^k - 1) + 1\big) = \nu_2\big(3^s \cdot 2^k - (3^s - 1)\big).$$
Note that $\nu_2(3^s \cdot 2^k) = k$ since $3^s$ is odd. By the Lifting The Exponent (LTE) Lemma:
- For odd $s$: $\nu_2(3^s - 1) = 1 < k$, so by the ultrametric inequality $\nu_2(A - B) = \min(\nu_2(A), \nu_2(B)) = 1$.
- For even $s = 2m$ ($m \ge 1$): $\nu_2(3^{2m} - 1) = \nu_2(3^2 - 1) + \nu_2(m) = \nu_2(m) + 3$.
  - If $\nu_2(m) + 3 < k$, the valuation equals $\nu_2(m) + 3$.
  - If $\nu_2(m) + 3 > k$, the valuation equals $k$.
  - If $\nu_2(m) + 3 = k$, both terms have exact valuation $k$, so their odd parts subtract to an even integer, strictly raising the valuation to $\ge k + 1$. $\square$

---

## 5. Empirical Structural Observations

Computational experiments across odd integers up to $10^5$ and structured $60$-bit inputs (reproducible via [`experiments/structural_study.py`](../experiments/structural_study.py)) establish five qualitative mechanisms that organize Collatz trajectories:

1. **Bit-Length Overshoot Bound:**
   - Repunits $2^k - 1$ exhibit the largest structured overshoot, with max-to-initial bit-length ratio approaching $\log_2 3 \approx 1.585$ as $k$ grows (e.g., $k=30 \to 1.567$, $k=40 \to 1.575$, $k=50 \to 1.580$, $k=60 \to 1.583$), because $k$ countdown steps multiply by $(3/2)^k$, adding $\approx k \log_2(3/2) \approx 0.585k$ bits.
   - Sparse inputs $2^k + 1$ and alternating inputs $(2^{2n}-1)/3$ exhibit zero overshoot (ratio $1.000$).
2. **Resistance via $\operatorname{rk}$-Sawtooth Cycling:**
   - Long-lived orbits (such as $n = 27, 31$) consist of nested countdown waves $\operatorname{rk}: k \to k-1 \to \dots \to 1 \to k' \to \dots$. Each $\operatorname{rk}=1$ hit with $g_1 \ge 2$ ($\nu_2 = 2$) or $g_1 = 1, B_2 \ge 2$ ($\nu_2 = 3$) causes only a modest contraction before generating a new trailing block of length $k' \in [2, 6]$.
3. **Collapse via Near-Alternating Tails:**
   - Every large division event ($\nu_2 \ge 4$) is mediated by an accumulated right-aligned near-alternating tail (`...10101`), acting as a fuse ignited by $+1$ (Theorem 3.2 & Theorem 3.3).
4. **Dominant Attractor Funnel:**
   - Across all $499$ odd integers in $[3, 999]$, **$468/499$ ($93.8\%$)** pass through $5 = \texttt{101}_2$ before reaching $1$, and **$238/499$ ($47.7\%$)** funnel through the terminal chain $35 \to 53 \to 5 \to 1$ (including the entire resistant family $27, 31, 47, 55, 71, 73, 91, 97, 129, 231, 703, 871$, whose tail descent from their last bit-length increase is exactly $3$ odd steps). Other trajectories bypass $53$ via $13 \to 5 \to 1$ ($225$ visits to $13$) or hit $1$ directly via higher alternating numbers $21, 85, 341, \dots$.
5. **Carry-Injection Pruning:**
   - While pure $3^s$ multiplication fragments an isolated block into an exponentially widening group structure, periodic $+1$ carry injections prune alternating singleton fragments and act as a structural governor suppressing group-count explosion.
