# 17. Stern–Brocot $SL_2(\mathbb{Z})$ Tree, Universal Christoffel Coprimality & Unbounded-$m$ Extremality

This monograph launches a cross-domain attack on the **unbounded-$m$ Collatz cycle exact divisibility equation**

$$\big(2^S - 3^K\big) \cdot t_{\min} \;=\; B_S(w) \;=\; \sum_{j=0}^{K-1} 3^{K-1-j}\, 2^{a_j} \qquad (0 = a_0 < a_1 < \dots < a_{K-1} < S)$$

through combinatorics on words, the Stern–Brocot $SL_2(\mathbb{Z})$ tree, and discrete geometry of Christoffel/Sturmian words. Its central result is **100% unconditional** — requiring **neither Baker/LMN linear forms in logarithms nor any computational verification floor** — yet eliminates infinite families of Collatz cycles of **arbitrary unbounded $m \to \infty$**.

Every theorem below is machine-verified with zero `sorry`, zero `native_decide`, and zero custom axioms in [`lean/CollatzResearch/Doc17SternBrocotChristoffel.lean`](../lean/CollatzResearch/Doc17SternBrocotChristoffel.lean) and verified computationally in [`src/collatz_research/phase_dynamics.py`](../src/collatz_research/phase_dynamics.py).

---

## 1. The Stern–Brocot $SL_2(\mathbb{Z})$ Determinant Law & Universal Christoffel Coprimality

For any binary parity word $w \in \{0, 1\}^S$ with $K = |w|_1$ ones at positions $0 \le a_0 < a_1 < \dots < a_{K-1} < S$, define its signed denominator $D(w) = 2^S - 3^K \in \mathbb{Z}$ and its Collatz numerator $B(w) = \sum_{j=0}^{K-1} 3^{K-1-j} 2^{a_j} \in \mathbb{N}$. Under word concatenation, $(B, D)$ obeys the exact affine-homomorphism laws:

$$B(uv) \;=\; 3^{K_v} B(u) + 2^{S_u} B(v), \qquad D(uv) \;=\; 3^{K_v} D(u) + 2^{S_u} D(v).$$

Generate the **Stern–Brocot tree of Christoffel pairs** inductively from the root pair $(u_0, v_0) = (\texttt{1}, \texttt{0})$ via the left and right mediant rules $(u, v) \mapsto (u, uv)$ and $(u, v) \mapsto (uv, v)$.

### Theorem 17.1 (Stern–Brocot $SL_2(\mathbb{Z})$ Determinant Law, Universal Christoffel Coprimality & Unconditional Non-Existence of Balanced Cycles)

*Lean 4 verification:* [`theorem_17_1_stern_brocot_determinant`](../lean/CollatzResearch/Doc17SternBrocotChristoffel.lean), [`theorem_17_1_universal_christoffel_coprime`](../lean/CollatzResearch/Doc17SternBrocotChristoffel.lean), [`theorem_17_1_no_christoffel_cycle`](../lean/CollatzResearch/Doc17SternBrocotChristoffel.lean)

1. **Stern–Brocot $2,3$-Smooth Determinant Law:** For EVERY Stern–Brocot pair $(u, v)$ at arbitrary depth $d \ge 0$,
   $$S_v K_u - K_v S_u \;=\; 1, \qquad \exists \alpha, \beta \in \mathbb{N}:\; B(u)\, D(v) - B(v)\, D(u) \;=\; 2^\alpha\, 3^\beta.$$
2. **Universal Christoffel Coprimality (Unbounded $m$):** For EVERY coprime pair $(K, S)$ with $1 \le K \le S$ and EVERY cyclic rotation $r \in \mathbb{N}$, the lower Christoffel parity word $w_{\mathrm{Chr}}(K, S)$ (with ones at $a_j = \lfloor j S / K \rfloor$) satisfies:
   $$\gcd\!\big(\,|2^S - 3^K|,\; B_S(\sigma^r w_{\mathrm{Chr}}(K, S))\,\big) \;=\; 1.$$
3. **Unconditional Unbounded-$m$ Non-Existence of Balanced / Sturmian / Christoffel Cycles:** NO non-trivial positive integer Collatz cycle `IsMinCycle tMin S` ($t_{\min} \ge 2$, arbitrary unbounded $m \ge 1$) can EVER have a parity word equal to any cyclic rotation $\sigma^r (w_0^d)$ ($d \ge 1$) of a Christoffel/balanced word $w_0$! (100% unconditional — ZERO Baker/LMN, ZERO Barina floor!)

**Proof.**
1. At the root $(u, v) = (\texttt{1}, \texttt{0})$, $B(u)D(v) - B(v)D(u) = 1 \cdot 1 - 0 \cdot (-1) = 1 = 2^0 3^0$. Under $(u, v) \mapsto (u, uv)$, substituting the concatenation formulas for $B(uv)$ and $D(uv)$ cancels the $B(u)D(u)$ term and scales the determinant by $2^{S_u}$; under $(u, v) \mapsto (uv, v)$, it cancels $B(v)D(v)$ and scales the determinant by $3^{K_v}$.
2. Every coprime $(K, S)$ with $1 \le K \le S$ appears as $w_0 = u$ or $w_0 = v$ in the Stern–Brocot tree (by Euclidean induction on $S$). Since $B(u)D(v) - B(v)D(u) = 2^\alpha 3^\beta$ and $\gcd(|D(w_0)|, 6) = 1$ (from $D(w_0) = 2^{S_0} - 3^{K_0}$ odd and coprime to $3$), any common divisor of $|D(w_0)|$ and $B(w_0)$ must divide $2^\alpha 3^\beta$, hence equals $1$. By exact rotation invariance of $\gcd(|D(w)|, B(w))$ (Theorem 17.3(1)), coprimality extends to every cyclic shift $\sigma^r w_0$.
3. If a cycle had parity word $\sigma^r(w_0^d)$, exact period-repetition identities give $D(w_0) \cdot B(w_0^d) = B(w_0) \cdot D(w_0^d)$. Since $D(w_0^d) \mid B(w_0^d)$, we obtain $|D(w_0)| \mid B(w_0)$, contradicting $\gcd(|D(w_0)|, B(w_0)) = 1$ unless $|D(w_0)| = 1$. By Gersonides's Twin (Theorem 16.1), $2^{S_0} - 3^{K_0} = 1$ forces $(K_0, S_0) = (1, 2)$, which gives the trivial cycle $t_{\min} = 1$, contradicting $t_{\min} \ge 2$. $\square$

---

## 2. Five-Line Integer Proof of Halbeisen–Hungerbühler Extremality & Universal 2-Fold Dynamic Range

For arbitrary unbounded-$m$ parity words $w \in \{0, 1\}^S$ with $K$ ones, define the floor and ceiling Christoffel numerators:

$$B_{\mathrm{floor}}(K, S) \;=\; \sum_{j=0}^{K-1} 3^{K-1-j}\, 2^{\lfloor j S / K \rfloor}, \qquad B_{\mathrm{ceil}}(K, S) \;=\; \sum_{j=0}^{K-1} 3^{K-1-j}\, 2^{\lceil j S / K \rceil}.$$

### Theorem 17.2 (Halbeisen–Hungerbühler Min–Max Extremality, Exact Doubling Identity & Universal 2-Fold Dynamic Range)

*Lean 4 verification:* [`theorem_17_2_corner_bounds`](../lean/CollatzResearch/Doc17SternBrocotChristoffel.lean), [`theorem_17_2_christoffel_extremality`](../lean/CollatzResearch/Doc17SternBrocotChristoffel.lean), [`theorem_17_2_christoffel_doubling`](../lean/CollatzResearch/Doc17SternBrocotChristoffel.lean), [`theorem_17_2_strict_envelope_and_dynamic_range`](../lean/CollatzResearch/Doc17SternBrocotChristoffel.lean)

1. **Corner Bounds:** Every parity word $w$ of $K$ ones and length $S$ satisfies $3^K - 2^K \le B_S(w) \le 2^{S - K}(3^K - 2^K)$.
2. **Exact Christoffel Min–Max Extremality (Halbeisen–Hungerbühler 1997):** For EVERY parity word $w$ of arbitrary unbounded $m$, there exist cyclic shifts $r_1, r_2$ such that:
   $$B_S(\sigma^{r_1} w) \;\le\; B_{\mathrm{floor}}(K, S) \qquad \text{and} \qquad B_{\mathrm{ceil}}(K, S) \;\le\; B_S(\sigma^{r_2} w).$$
3. **Exact Christoffel Doubling Identity:** Whenever $\gcd(K, S) = 1$ ($1 \le K \le S$),
   $$B_{\mathrm{ceil}}(K, S) + 3^{K - 1} \;=\; 2\, B_{\mathrm{floor}}(K, S),$$
   and whenever also $2 \le K$ and $3^K < 2^S$, $(K + 1) \cdot 3^{K - 1} < 2\, B_{\mathrm{floor}}(K, S)$.
4. **Strict Envelope & Universal 2-Fold Dynamic Range (Arbitrary Unbounded $m$):** For EVERY primitive non-trivial positive integer cycle `IsMinCycle tMin S` ($t_{\min} \ge 2$, $\gcd(K, S) = 1$), letting $x_{\max}$ be the maximum odd iterate along the cycle:
   $$\big(2^S - 3^K\big) \cdot t_{\min} \;<\; B_{\mathrm{floor}}(K, S) \qquad \text{and} \qquad 2 K \cdot t_{\min} \;<\; (K + 1) \cdot x_{\max}.$$
   In particular, EVERY primitive non-trivial Collatz cycle — regardless of how large $m$ is — MUST span a **near-2-fold dynamic range** $x_{\max} / t_{\min} > 2 - \frac{2}{K + 1}$!

**Proof.** Consider the $K$-periodic integer deviation $g(j) = K a_j - S j$ on the extended sequence $a_{j + K} = a_j + S$. Pick $j_{\max}$ maximizing $g(j)$ over $0 \le j < K$. Shifting the word to start at $a_{j_{\max}}$ yields new 1-positions $a'_i = a_{j_{\max} + i} - a_{j_{\max}}$ satisfying $K a'_i - S i = g(j_{\max} + i) - g(j_{\max}) \le 0$, hence $a'_i \le \lfloor i S / K \rfloor$ term-by-term for every $0 \le i < K$, proving $B_S(\sigma^{r_1} w) \le B_{\mathrm{floor}}(K, S)$ in five lines of integer arithmetic! Choosing $j_{\min}$ minimizing $g(j)$ gives $a''_i \ge \lceil i S / K \rceil$ term-by-term, proving $B_S(\sigma^{r_2} w) \ge B_{\mathrm{ceil}}(K, S)$. For $\gcd(K, S) = 1$, every $1 \le j < K$ has $K \nmid j S$, so $\lceil j S / K \rceil = \lfloor j S / K \rfloor + 1$ while $j = 0$ stays $0$, giving $B_{\mathrm{ceil}} + 3^{K-1} = 2 B_{\mathrm{floor}}$. Strict inequality in (4) follows from Theorem 17.1(3) (a cycle cannot attain equality with $B_{\mathrm{floor}}$), and combining $(2^S - 3^K) t_{\min} < B_{\mathrm{floor}}$, $(2^S - 3^K) x_{\max} \ge B_{\mathrm{ceil}} = 2 B_{\mathrm{floor}} - 3^{K-1}$, and $(K+1) 3^{K-1} < 2 B_{\mathrm{floor}}$ yields $2 K t_{\min} < (K + 1) x_{\max}$. $\square$

---

## 3. Rotation-Invariance of $\gcd(D, B)$ & Unconditional Exclusion of Pure $m = K$ Cycles

### Theorem 17.3 (Rotation-Invariance & Unconditional Non-Existence of Pure $m = K$ / $S \ge 2K$ Cycles)

*Lean 4 verification:* [`theorem_17_3_gcd_rotWord_invariant`](../lean/CollatzResearch/Doc17SternBrocotChristoffel.lean), [`theorem_17_3_no_pure_m_eq_K_cycle`](../lean/CollatzResearch/Doc17SternBrocotChristoffel.lean)

1. **Exact Cyclic GCD Invariance:** For EVERY parity word $w$ with $1 \le K = |w|_1$ and EVERY rotation $r \in \mathbb{N}$,
   $$\gcd\!\big(|2^S - 3^K|,\; B_S(\sigma^r w)\big) \;=\; \gcd\!\big(|2^S - 3^K|,\; B_S(w)\big).$$
2. **Unconditional Exclusion of ALL Pure $m = K$ Cycles (Arbitrary Unbounded $m$):** Every parity word whose odd steps are separated by at least one even step (so every local minimum has rise $k_i = 1$, giving $m = K$) satisfies $S \ge 2K$. For ANY non-trivial Collatz cycle `IsMinCycle tMin S` ($t_{\min} \ge 2$), $2K \le S$ is **100% unconditionally impossible** (since $4^K \le 2^S \implies 4^K t_{\min}^K \le 2^S t_{\min}^K < (3 t_{\min} + 1)^K$, contradicting $3 t_{\min} + 1 < 4 t_{\min}$ for $t_{\min} \ge 2$).

Reproducible via `PYTHONPATH=src python3 -m collatz_research.cli christoffel` or `experiments/frontier_study.py christoffel`.
