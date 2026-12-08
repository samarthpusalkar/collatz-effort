# 5. Base-Agnostic Algebra, Binomial Waves, 2-Adic Diophantine Encoding & Density Laws

This document abstracts binary blocks and carries into a base-agnostic algebraic framework of power-of-$2$ boundaries, connects $3^S$ to carry resolution over Pascal's triangle, gives an exact implicit $2$-adic Diophantine encoding of repunit trajectories, and proves exact periodicity and density laws for isolated and carry-driven groups.

---

## 1. Base-Agnostic Boundary Representation

Rather than viewing an odd integer $x$ as a base-$2$ bit string, express it as an alternating sum of upper and lower exponent boundaries:

$$x = \sum_{i=1}^{m} \big(2^{U_i} - 2^{L_i}\big), \qquad 0 = L_1 < U_1 < L_2 < U_2 < \dots < L_m < U_m$$

- A block of $k$ ones is the boundary pair $(U_i, L_i)$ with $U_i - L_i = k$.
- A gap of $g$ zeros is the inter-boundary spacing $g_i = L_{i+1} - U_i$ (since bit positions $L_i, \dots, U_i - 1$ are `1`s and positions $U_i, \dots, L_{i+1} - 1$ are `0`s).
- Multiplying by $3 = 2^1 + 2^0$ acts as a **wave-duplication operator** on boundaries:
  $$3x = \sum_{i=1}^{m} \big(2^{U_i + 1} - 2^{L_i + 1}\big) + \big(2^{U_i} - 2^{L_i}\big)$$
- Adding $+1$ annihilates the lowest negative boundary ($-2^0 + 1 = 0$), exposing a positive power of $2$ for division.
- **2-adic resonance with $-1/3$:** The alternating pattern $\sum_{j=0}^{n-1} 4^j = (4^n - 1)/3$ converges in the $2$-adic integers $\mathbb{Z}_2$ to:
  $$1 + 4 + 16 + 64 + \dots = \frac{1}{1 - 4} = -\frac{1}{3} \in \mathbb{Z}_2.$$
  Thus, big-division collapse events (Theorems 3.2 and 3.3) occur precisely when the right tail of $x$ closely approximates $-1/3$ in the $2$-adic metric, causing $3x + 1 \approx 3(-1/3) + 1 = 0$ to vanish to high $2$-adic order!

---

## 2. Binomial Wave Expansion of $3^S$

Writing $3 = 2 + 1$, repeated multiplication by $3$ branches into $2^S$ shift/stay leaves whose counts are given by Pascal's triangle:

$$3^S = (2 + 1)^S = \sum_{j=0}^{S} \binom{S}{j} 2^j$$

More generally, an isolated boundary pair $(2^U - 2^L)$ under $3^S$ expands into a **binomial wave**:

$$3^S(2^U - 2^L) = \sum_{j=0}^{S} \binom{S}{j}\big(2^{U+j} - 2^{L+j}\big)$$

The binary digits of $3^S$ — and hence its Hamming weight $\omega(3^S)$ — are obtained by performing a single right-to-left binary carry sweep over the $S$-th row of Pascal's triangle:
- Start with coefficient array $c_j = \binom{S}{j}$ for $j = 0, \dots, S$.
- At each power $2^j$: $\text{total}_j = c_j + \text{carry}_j$, emit bit $\text{total}_j \bmod 2$, and propagate $\text{carry}_{j+1} = \lfloor \text{total}_j / 2 \rfloor$.

**Example ($S = 4$, row `[1, 4, 6, 4, 1]`):**

| Power $2^j$ | $\binom{4}{j}$ | Carry in | Total | Bit ($\bmod 2$) | Carry out |
|---|---:|---:|---:|---:|---:|
| $2^0$ | $1$ | $0$ | $1$ | **1** | $0$ |
| $2^1$ | $4$ | $0$ | $4$ | **0** | $2$ |
| $2^2$ | $6$ | $2$ | $8$ | **0** | $4$ |
| $2^3$ | $4$ | $4$ | $8$ | **0** | $4$ |
| $2^4$ | $1$ | $4$ | $5$ | **1** | $2$ |
| $2^5$ | $0$ | $2$ | $2$ | **0** | $1$ |
| $2^6$ | $0$ | $1$ | $1$ | **1** | $0$ |

Reading bottom-to-top gives $3^4 = \texttt{1010001}_2 = 81$. See [`experiments/visualize_binomial.py`](../experiments/visualize_binomial.py) for an interactive terminal visualization of the $(2+1)^S$ expansion tree.

---

## 3. Exact Repunit Decay & Implicit 2-Adic Diophantine Encoding

### Theorem 5.1 (Exact Decay of $2^k - 1$ and Initial 2-Adic Valuation)

For any integer $k \ge 1$, under the standard Collatz map ($n \mapsto 3n+1$ for odd, $n \mapsto n/2$ for even):

1. Starting from $x_0 = 2^k - 1$, the trajectory executes **exactly $k$ odd steps and $k$ even steps ($2k$ total steps)** to reach the even decay boundary:
   $$E_0(k) = 3^k - 1 = \sum_{j=1}^{k} \binom{k}{j} 2^j.$$
2. The immediate division depth $\tau_1 = \nu_2(3^k - 1)$ at the decay boundary is given in closed form by:
   $$\tau_1 = \nu_2(3^k - 1) = \begin{cases} 1 & \text{if } k \text{ is odd}, \\ \nu_2(k) + 2 & \text{if } k \text{ is even}. \end{cases}$$

**Proof.** Part (1) is the $y = 0$ specialization of Theorem 1.3 ($x_n = 3^n \cdot 2^{k-n} - 1$ for $0 \le n \le k$). Part (2) follows directly from the Lifting The Exponent (LTE) Lemma: for odd $k$, $3^k - 1 \equiv 2 \pmod 4 \implies \nu_2 = 1$; for even $k = 2m$, $\nu_2(3^{2m} - 1) = \nu_2(3^2 - 1) + \nu_2(m) = 3 + (\nu_2(k) - 1) = \nu_2(k) + 2$. $\square$

---

### Theorem 5.2 (Implicit 2-Adic Diophantine Trajectory Encoding)

Starting from the decay boundary $E_0(k) = 3^k - 1$, define recursively the sequence of even-division depths $\tau_1, \tau_2, \dots$ and cumulative divisions $C_m = \sum_{j=1}^{m} \tau_j$:

$$\tau_1 = \nu_2(3^k - 1), \qquad \tau_m = \nu_2\!\left(3^{k+m-1} - 3^{m-1} + \sum_{i=1}^{m-1} 3^{m-1-i} 2^{C_i}\right) - C_{m-1} \quad (m \ge 2)$$

Then:
1. The $m$-th odd state after the decay boundary is the exact rational expression:
   $$O_m = \frac{3^{k+m-1} - 3^{m-1} + \sum_{i=1}^{m-1} 3^{m-1-i} 2^{C_i}}{2^{C_m}}.$$
2. The trajectory reaches $1$ if and only if there exists a minimal integer $M \ge 1$ satisfying the exponential Diophantine identity:
   $$2^{C_M} - \sum_{i=1}^{M-1} 3^{M-1-i} 2^{C_i} = 3^{k+M-1} - 3^{M-1}.$$
3. When such $M$ exists, the exact number of standard Collatz steps remaining from $3^k - 1$ to $1$ is $S_{\text{rem}}(k) = (M - 1) + C_M$, and the **exact total standard steps** from $2^k - 1$ to $1$ is:
   $$T(k) = 2k + (M - 1) + \sum_{j=1}^{M} \tau_j$$
   (consisting of $k + M - 1$ odd steps and $k + C_M$ even steps).

**Proof.** Base $m = 1$: $O_1 = (3^k - 1)/2^{\tau_1}$ is odd by definition of $\tau_1$. Inductively,
$$3 O_m + 1 = \frac{3^{k+m} - 3^m + \sum_{i=1}^{m-1} 3^{m-i} 2^{C_i} + 2^{C_m}}{2^{C_m}} = \frac{3^{k+m} - 3^m + \sum_{i=1}^{m} 3^{m-i} 2^{C_i}}{2^{C_m}}.$$
The $2$-adic valuation of $3O_m + 1$ is therefore $\tau_{m+1} = \nu_2(\text{numerator}) - C_m$, and dividing by $2^{\tau_{m+1}}$ recovers $O_{m+1}$. Setting $O_M = 1$ yields the Diophantine identity directly. Adding the $2k$ steps of Theorem 5.1 to the $(M-1)$ odd steps and $C_M$ even steps after $3^k - 1$ gives $T(k) = 2k + (M-1) + C_M$. $\square$

> **Honest complexity note:** Theorem 5.2 is an exact algebraic reformulation (closely related to the classical Böhm–Sontacchi / Terras parity-vector equation). While it compresses the entire post-decay trajectory into a single Diophantine constraint, evaluating $\tau_1, \dots, \tau_M$ sequentially has the same computational complexity as iterating the Collatz map itself; it does not provide a closed-form shortcut for total stopping time.

---

## 4. Window Periodicity & Exact Bit-Density Laws

### Theorem 5.3 (Isolated Non-$\operatorname{rk}$ Window Periodicity and Exact Density)

Consider an isolated non-rightmost block $G = 2^k - 1$ scaling purely as $G_t = 3^t(2^k - 1)$ (while shielded from carries from the right, i.e., gap $g > t \log_2 3$). Observe the lowest $l$ bits of $G_t$ under the strict bound **$l \le k$**:

1. **Exact modular reduction:** Because $l \le k$, $2^k \cdot 3^t \equiv 0 \pmod{2^l}$, so the lowest $l$-bit window equals:
   $$W_l(t) = G_t \bmod 2^l = \big(-3^t\big) \bmod 2^l = 2^l - (3^t \bmod 2^l).$$
2. **Exact $100\%$-density period (LTE):** The multiplicative order of $3$ modulo $2^l$ is $P(l) = 1$ ($l=1$), $P(l) = 2$ ($l=2$), and **$P(l) = 2^{l-2}$ for all $l \ge 3$**. Consequently, $W_l(t)$ returns to the all-ones state $2^l - 1$ ($100\%$ density) at **every multiple of $t = 2^{l-2}$** (verified computationally up to $l = 100, t = 2^{98}$ via modular exponentiation!).
3. **Exact period-averaged density (the $\bmod 8$ invariant):** Because $3^t \pmod 8$ takes only the two values $\{1, 3\}$ (index-$2$ subgroup of $(\mathbb{Z}/2^l\mathbb{Z})^\times$), we have $-3^t \equiv 7 = \texttt{111}_2$ ($t$ even) or $5 = \texttt{101}_2$ ($t$ odd) modulo $8$. Therefore:
   - **Bit $0$** is always `1` (density $1$),
   - **Bit $1$** alternates `1, 0` (density $1/2$),
   - **Bit $2$** is **always `1`** (density $1$), and
   - **Bits $3, \dots, l-1$** range uniformly over all $2^{l-3}$ binary combinations across the period $2^{l-2}$ (density $1/2$ each).

   Hence for every $l \ge 3$, the **exact average Hamming weight and density** over one full period are:
   $$\mathbb{E}_{t \in [0, 2^{l-2})}\big[\omega(W_l(t))\big] = 1 + \frac{1}{2} + 1 + \frac{l - 3}{2} = \frac{l + 2}{2}, \qquad \rho(l) = \frac{1}{2} + \frac{1}{l}.$$
   As $l \to \infty$ (with $k \ge l$), the window density converges to **exactly $1/2$**.

**Proof.** For $l \ge 3$, $\nu_2(3^t - 1) \ge l \iff t$ is even and $\nu_2(t) + 2 \ge l \iff 2^{l-2} \mid t$ (LTE Lemma). Thus $\langle 3 \rangle \subset (\mathbb{Z}/2^l\mathbb{Z})^\times$ has order $2^{l-2}$ and consists precisely of all residues $\equiv 1 \text{ or } 3 \pmod 8$. Negating gives all residues $\equiv 5 \text{ or } 7 \pmod 8$ in $[0, 2^l)$, which uniquely fixes bits $0$ and $2$ to `1` while visiting every combination of bit $1$ and bits $3 \dots l-1$ equally often. Summing the per-bit averages yields $(l+2)/2$. $\square$

> **Restriction warning ($l > k$):** When the observation window exceeds the initial block length ($l > k$), the upper term $2^k \cdot 3^t$ no longer vanishes modulo $2^l$, breaking the pure $-3^t$ period prediction (explicitly confirmed in `tests/test_theorems.py` for $k=13, l=100$ vs $k=130, l=100$).

---

## 5. Carry Superposition & The $\operatorname{rk}$ Wave Model

Because multiplication by $3$ is linear, carries arriving at an isolated block superpose additively rather than destroying linearity:

### Theorem 5.4 (Linear Carry Superposition Laws)

1. **Single carry injection:** If an isolated block $2^k - 1$ receives a single carry of magnitude $2^p$ at step $t_c$, its state for all $t \ge t_c$ is:
   $$G_{\text{new}}(t) = 3^t(2^k - 1) + 3^{t - t_c} 2^p$$
   producing a deterministic phase shift in bits $\ge p$ while leaving bits $< p$ untouched.
2. **Periodic carry injection:** If carries of magnitude $2^p$ arrive at steps $t_m = mP$ for $m = 1, \dots, N$ where $N = \lfloor t/P \rfloor$:
   $$G_{\text{periodic}}(t) = 3^t(2^k - 1) + \sum_{m=1}^{N} 3^{t - mP} 2^p = 3^t(2^k - 1) + 2^p \cdot 3^{t \bmod P} \cdot \frac{3^{NP} - 1}{3^P - 1}.$$
3. **Continuous $\operatorname{rk}$ carry annihilation:** During the countdown phase ($0 \le s < k$) of a rightmost block $2^k - 1$, Theorem 4.3 injects carry $2^i$ at every step $i = 0, \dots, s - 1$. By linear superposition:
   $$U_s = 3^s(2^k - 1) + \sum_{i=0}^{s-1} 3^{s-1-i} 2^i = \big(3^s 2^k - 3^s\big) + \big(3^s - 2^s\big) = 3^s 2^k - 2^s.$$
   The geometric carry wave $\sum_{i=0}^{s-1} 3^{s-1-i} 2^i = 3^s - 2^s$ **exactly cancels** the destructive $-3^s$ tail!
4. **Rightmost $l$-bit window of the trimmed countdown state $C^{(s)}(2^k - 1) = 3^s 2^{k-s} - 1$:**
   - For $l \le k - s$: $C^{(s)}(2^k - 1) \equiv 2^l - 1 \pmod{2^l}$ (solid block of $l$ ones, density $100\%$).
   - For $l > k - s$: letting $m = l - (k - s)$ be the number of bits breaching above the solid block, the upper $m$ bits are identically $(3^s - 1) \bmod 2^m$. Because $3^s - 1 \equiv 0 \text{ or } 2 \pmod 8$, bits $0$ and $2$ of $(3^s - 1)$ are always `0`, giving the exact period-averaged count (for $m \ge 3$):
     $$\mathbb{E}\big[\omega_l\big(C^{(s)}(2^k - 1)\big)\big] = (k - s) + \frac{m - 2}{2} = \frac{l + k - s - 2}{2}.$$
   - Taking $l$ large enough to cover the entire bit-length removes the modulo and recovers **Theorem 4.5** identically: $\omega(C^{(s)}(2^k - 1)) = (k - s) + \omega(3^s) - 1$.
