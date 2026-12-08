# 4. Unshifted Block Decomposition & Exact Countdown Popcount

This document eliminates repeated bit-shifting from the Collatz recurrence to obtain an exact additive **block decomposition theorem**, characterizes the precise timing of inter-block carry collisions, derives an **exact closed-form popcount formula** during countdown phases, and identifies the irreducible number-theoretic barrier $\omega(3^s)$.

---

## 1. The Unshifted Collatz Recurrence

### Theorem 4.1 (Unshifted Collatz Equivalence)

Define the **unshifted Collatz sequence** $\{U_n\}_{n \ge 0}$ for an odd positive integer $x$ by:

$$U_0 = x, \qquad U_{n+1} = 3 U_n + \operatorname{LSB}(U_n)$$

where $\operatorname{LSB}(u) = u \mathbin{\&} (-u) = 2^{\nu_2(u)}$ is the value of the lowest set bit of $u$. Then for every $t \ge 0$, the $t$-th odd Collatz iterate is recovered exactly by stripping trailing zeros:

$$C^{(t)}(x) = \frac{U_t}{2^{\nu_2(U_t)}}$$

**Proof.** By induction on $t$. At $t = 0$, $U_0 = x$ is odd so $\nu_2(U_0) = 0$ and $C^{(0)}(x) = x$. Suppose $U_t = 2^{V_t} C^{(t)}(x)$ where $V_t = \nu_2(U_t)$ and $C^{(t)}(x)$ is odd. Then $\operatorname{LSB}(U_t) = 2^{V_t}$, so:
$$U_{t+1} = 3 \cdot 2^{V_t} C^{(t)}(x) + 2^{V_t} = 2^{V_t} \big(3 C^{(t)}(x) + 1\big) = 2^{V_t + \nu_2(3C^{(t)}(x) + 1)} C^{(t+1)}(x).$$
Since $C^{(t+1)}(x)$ is odd, $\nu_2(U_{t+1}) = V_t + \nu_2(3C^{(t)}(x)+1)$, and dividing out $2^{\nu_2(U_{t+1})}$ yields $C^{(t+1)}(x)$. $\square$

---

## 2. Multi-Block Additive Decomposition

### Theorem 4.2 (The Block Decomposition Theorem)

Decompose an odd integer $x$ into its integer block values $x = G_{\text{non-rf}} + G_{\text{rf}}$, where $G_{\text{rf}} = 2^{\operatorname{rk}(x)} - 1$ is the rightmost block and $G_{\text{non-rf}} = \sum_{i=2}^m G(k_i, B_i)$ is the sum of all blocks to its left. Define $R_0 = G_{\text{rf}}$ and evolve:

$$R_{s+1} = 3 R_s + \operatorname{LSB}\big(G_{\text{non-rf}} \cdot 3^s + R_s\big)$$

Then for every step $t \ge 0$:

$$U_t = G_{\text{non-rf}} \cdot 3^t + R_t, \qquad C^{(t)}(x) = \frac{U_t}{2^{\nu_2(U_t)}}.$$

**Proof.** Direct induction using Theorem 4.1:
$$U_{s+1} = 3(G_{\text{non-rf}} \cdot 3^s + R_s) + \operatorname{LSB}(U_s) = G_{\text{non-rf}} \cdot 3^{s+1} + \big(3 R_s + \operatorname{LSB}(U_s)\big) = G_{\text{non-rf}} \cdot 3^{s+1} + R_{s+1}. \quad \square$$

**Structural interpretation:**
- **Non-rightmost blocks are algebraically inert:** Their exact unshifted contribution at step $t$ is simply $G_i \cdot 3^t$, with constant $2$-adic valuation $\nu_2(G_i \cdot 3^t) = \nu_2(G_i) = k_i$.
- **The rightmost block is the sole active agent:** All $+1$ additions attach to $R_s$, coupled to the upper blocks **exclusively** through the single scalar bit $\operatorname{LSB}(U_s)$.

---

## 3. Isolated Trailing-Zero Growth & Collision Timing

### Theorem 4.3 (Unshifted Countdown Valuation)

For an isolated rightmost block $G_{\text{rf}} = 2^k - 1$ ($k \ge 1$) evolving via $U_0 = 2^k - 1$, $U_{s+1} = 3U_s + \operatorname{LSB}(U_s)$:

1. For all $0 \le s \le k - 1$:
   $$U_s = 3^s \cdot 2^k - 2^s \qquad \text{and} \qquad \nu_2(U_s) = s.$$
2. At $s = k$:
   $$U_k = 2^k(3^k - 1) \qquad \text{and} \qquad \nu_2(U_k) = k + \nu_2(3^k - 1) \ge k + 1.$$

**Proof.** Induction on $s$: at $s = 0$, $U_0 = 2^k - 1$. For $0 \le s < k$, $U_s = 2^s(3^s \cdot 2^{k-s} - 1)$ has an odd parenthesized factor (since $k - s \ge 1$), so $\nu_2(U_s) = s$ and $\operatorname{LSB}(U_s) = 2^s$. Therefore:
$$U_{s+1} = 3(3^s \cdot 2^k - 2^s) + 2^s = 3^{s+1} \cdot 2^k - 2^{s+1}.$$
At $s = k$, $U_k = 3^k \cdot 2^k - 2^k = 2^k(3^k - 1)$, giving $\nu_2(U_k) = k + \nu_2(3^k - 1) \ge k + 1$. $\square$

---

### Theorem 4.4 (The Collision Timing Law)

In the decomposition $U_s = G_{\text{non-rf}} \cdot 3^s + R_s$ of a multi-block odd integer $x$ with $\operatorname{rk}(x) = k$ and first gap $g_1$, let $p_{\min} = \nu_2(G_{\text{non-rf}}) = k + g_1$ be the starting bit position of the nearest non-rightmost block $G_2$.

1. While $\nu_2(R_s) < p_{\min}$, we have $\operatorname{LSB}(U_s) = \operatorname{LSB}(R_s)$ identically. Thus the **naive independent decomposition** (evolving $R_s$ with its own local LSB) is **100% exact** for every step strictly before the first step $s^*$ where $\nu_2(R_{s^*}) \ge p_{\min}$.
2. Because $\nu_2(R_s) = s < k < k + g_1$ throughout $0 \le s \le k - 1$ (Theorem 4.3), **no collision can ever occur before step $s = k$**.
3. Specifically, when $g_1 = 1$, $p_{\min} = k + 1 \le \nu_2(R_k) = k + \nu_2(3^k - 1)$, so the first collision happens at **exactly step $s^* = k$** (immediately at the end of the countdown). For larger gaps $g_1 \ge 2$, collision is delayed until the isolated $R_s$ valuation catches up to $k + g_1$ (for example, for $k = 1$, $\nu_2(R_s) = 2s$, giving exact collision step $s^* = \lceil (1 + g_1)/2 \rceil$).

**Proof.** Since $\nu_2(G_{\text{non-rf}} \cdot 3^s) = p_{\min}$ is invariant in $s$, the ultrametric property of $\nu_2$ yields $\nu_2(G_{\text{non-rf}} \cdot 3^s + R_s) = \nu_2(R_s)$ whenever $\nu_2(R_s) < p_{\min}$. The boundary $g_1 = 1$ follows immediately from Theorem 4.3(2). For $k = 1$, $R_0 = 1$ gives $R_s = 4^s$, so $\nu_2(R_s) = 2s \ge 1 + g_1 \iff s \ge \lceil (1+g_1)/2 \rceil$. $\square$

---

## 4. Exact Popcount Formula During Repunit Countdown

Let $\omega(n)$ denote the binary Hamming weight (popcount, number of `1`-bits) of $n$.

### Theorem 4.5 (Exact Countdown Popcount Formula)

For any repunit $x = 2^k - 1$ ($k \ge 1$) and every countdown step $s \in \{1, 2, \dots, k - 1\}$:

$$\omega\big(C^{(s)}(2^k - 1)\big) = \omega(3^s) + k - s - 1$$

with $\omega(C^{(0)}(2^k - 1)) = k$.

**Proof.** From Theorems 4.1 and 4.3, for $1 \le s \le k - 1$:
$$C^{(s)}(2^k - 1) = \frac{U_s}{2^s} = 3^s \cdot 2^{k-s} - 1 = \underbrace{(3^s - 1) \cdot 2^{k-s}}_{\text{upper bits } \ge k - s + 1} + \underbrace{(2^{k-s} - 1)}_{\text{lower bits } 0 \dots k - s - 1}.$$
Because $3^s$ is odd, $3^s - 1$ is even ($\nu_2(3^s - 1) \ge 1$), so the upper term has no bit below position $k - s + 1$, whereas the lower term occupies positions $0$ through $k - s - 1$. The two terms have **disjoint bit supports** (zero overlap, carry-free addition). Hence:
$$\omega\big(C^{(s)}(2^k - 1)\big) = \omega(3^s - 1) + \omega(2^{k-s} - 1) = \big(\omega(3^s) - 1\big) + (k - s) = \omega(3^s) + k - s - 1. \quad \square$$

**Corollary (Net popcount change over a countdown):**
- At the end of the countdown ($s = k - 1$): $\Delta\omega_{\text{countdown}} = \omega(3^{k-1}) - k$.
- Immediately after the jump event ($s = k$): $C^{(k)}(2^k - 1) = (3^k - 1)/2^{\nu_2(3^k - 1)}$, which has the same popcount as $3^k - 1$, namely $\omega(3^k) - 1$, giving total change $\omega(3^k) - 1 - k$.

---

## 5. The Irreducible Barrier: $\omega(3^s)$ and Phase-Boundary Information Loss

Theorem 4.5 cleanly separates the trajectory popcount into a trivial linear countdown residue $(k - s - 1)$ and the sequence $\omega(3^s)$ ([OEIS A011754](https://oeis.org/A011754)):

| $s$ | $3^s$ (binary) | $\omega(3^s)$ | Density $\omega(3^s)/\ell(3^s)$ |
|---:|---|---:|---:|
| $0$ | `1` | $1$ | $1.000$ |
| $1$ | `11` | $2$ | $1.000$ |
| $2$ | `1001` | $2$ | $0.500$ |
| $3$ | `11011` | $4$ | $0.800$ |
| $4$ | `1010001` | $3$ | $0.429$ |
| $5$ | `11110011` | $6$ | $0.750$ |
| $6$ | `1011011001` | $6$ | $0.600$ |
| $7$ | `100010001011` | $5$ | $0.417$ |
| $8$ | `1100110100001` | $6$ | $0.462$ |
| $9$ | `100110011100011` | $8$ | $0.533$ |

### Why Recursive Re-Decomposition Is a Telescope, Not a Closed-Form Solution

One might hope to chain Theorems 4.2 and 4.5 indefinitely: run the countdown in closed form, perform the $\operatorname{rk}=1$ step, re-decompose the resulting multi-block integer, and repeat. Computationally (see `recursive_phase_trace` in [`src/collatz_research/decomposition.py`](../src/collatz_research/decomposition.py)):

1. **Within each countdown phase ($0 \le s < \operatorname{rk}$):** Dynamics, trailing zeros, and popcount are solved in closed form.
2. **At each phase boundary ($s = \operatorname{rk}$, collision event):** The new block lengths and gaps after merging $G_{\text{non-rf}} \cdot 3^s$ with $R_s$ depend on the fine bit-level digits of $3^s$ at the collision boundary.
3. **Multiplicative independence of bases $2$ and $3$:** No closed form is known for the binary digits of $3^s$ or for $\omega(3^s)$ (conjectured to satisfy $\omega(3^s)/\log_2(3^s) \to 1/2$, empirically $\approx 0.515$ over $s \in [1, 199]$).

Thus, block decomposition acts as a **structural telescope**: it solves every countdown phase analytically and concentrates the entire difficulty of Collatz onto the multiplicative interaction between powers of $2$ and powers of $3$ — explored further from a base-agnostic perspective in [Section 5](05-base-agnostic-wave-model.md).
