# 18. Stern–Brocot Renormalization: Generalized Steiner 2-Block Non-Existence ($u^a v^b$) & Renormalized $r$-Block Exclusions (Unbounded Ordinary $m \to \infty$)

Classical Steiner (1977) and Simons–de Weger (2005) theory operates exclusively at **depth 0** of the Stern–Brocot tree, decomposing parity words into alternating blocks of $u_0 = \texttt{1}$ and $v_0 = \texttt{0}$ (where each block transition produces one classical local minimum, so the number of blocks equals $m$). This monograph lifts BOTH Steiner's 1-cycle theorem AND the Simons–de Weger $m$-cycle height/product machinery to **EVERY depth $d \ge 0$ of the infinite Stern–Brocot tree** — eliminating exponentially large families of cycles whose **ordinary $m$ is completely unbounded ($m \to \infty$)**!

Every theorem below is machine-verified with zero `sorry`, zero `native_decide`, and zero custom axioms in [`lean/CollatzResearch/Doc18SternBrocotRenormalization.lean`](../lean/CollatzResearch/Doc18SternBrocotRenormalization.lean) (using 192-bit traces in [`CertifiedTraces2.lean`](../lean/CollatzResearch/CertifiedTraces2.lean)) and verified computationally in [`src/collatz_research/phase_dynamics.py`](../src/collatz_research/phase_dynamics.py).

---

## 1. Generalized Steiner / Stern–Brocot 2-Block Non-Existence ($w = u^a v^b$, ZERO Barina Needed!)

At depth 0, a 1-cycle has parity word $\texttt{1}^a \texttt{0}^b$. At arbitrary depth $d \ge 0$, the exact Stern–Brocot generalization is a **2-block word** $w = u^a v^b$ ($a, b \ge 1$) over ANY Stern–Brocot pair $(u, v)$. Note that because $u$ and $v$ themselves contain arbitrarily many `10` transitions, a single 2-block word $u^a v^b$ has **arbitrary unbounded ordinary $m$** as $a, b \to \infty$!

### Theorem 18.1 (Generalized Steiner / Stern–Brocot 2-Block Non-Existence across the Entire Infinite Tree)

*Lean 4 verification:* [`theorem_18_1_two_block_divisibility_lock`](../lean/CollatzResearch/Doc18SternBrocotRenormalization.lean), [`theorem_18_1_same_sign_impossible`](../lean/CollatzResearch/Doc18SternBrocotRenormalization.lean), [`theorem_18_1_no_stern_brocot_two_block_cycle`](../lean/CollatzResearch/Doc18SternBrocotRenormalization.lean)

Let $(u, v)$ be ANY Stern–Brocot neighbor pair at arbitrary depth $d \ge 0$, let $a, b \ge 1$, and set $w = u^a v^b$, $K = K_w = a K_u + b K_v$, $S = S_w = a S_u + b S_v$, $D = 2^S - 3^K$.

1. **Exact Two-Way Quotient-Divisibility Lock (100% Unconditional):** Whenever $3^K < 2^S$ and $D \mid B(w)$, exact $SL_2(\mathbb{Z})$ cross-identities force BOTH:
   $$D \;\mid\; \big|2^{a S_u} - 3^{a K_u}\big| \qquad \text{and} \qquad D \;\mid\; \big|2^{b S_v} - 3^{b K_v}\big|.$$
2. **Same-Sign Case ($D(u) > 0 \land D(v) > 0$, 100% Unconditional — ZERO Baker, ZERO Barina!):** Since $D(u^a) + D(v^b)$ cannot dominate $D(u^a v^b) = 3^{b K_v} D(u^a) + 2^{a S_u} D(v^b)$, NO positive integer cycle of ANY $m$ can EVER have parity word $\sigma^r(u^a v^b)$.
3. **Straddling Case ($D(u) < 0 < D(v)$, ZERO Barina Needed!):** Assuming `LMN1995_GeneralBound` **ALONE** (zero computational verification floor required!), NO non-trivial positive integer cycle `IsMinCycle tMin S` ($t_{\min} \ge 2$) can EVER have parity word $\sigma^r(u^a v^b)$ at ANY depth $d \ge 0$ of the infinite Stern–Brocot tree!

**Proof.** From Theorem 17.1(1), $B(u)D(v) - B(v)D(u) = 2^\alpha 3^\beta$. Combining the concatenation and repetition identities yields the exact integer cross-identities:
$$D(u)\big(D(v) B(w) - B(v) D(w)\big) = 2^\alpha 3^{\beta + b K_v} D(u^a), \qquad D(v)\big(B(u) D(w) - D(u) B(w)\big) = 2^{\alpha + a S_u} 3^\beta D(v^b).$$
Since $\gcd(D(w), 6) = 1$, $D(w) \mid B(w)$ immediately forces $D(w) \mid |D(u^a)|$ and $D(w) \mid |D(v^b)|$. In the same-sign case $D(w) > D(u^a) > 0$, an immediate contradiction. In the straddling case, $D < 3^{a K_u}$ and $D < 2^{b S_v}$; splitting on whether $a S_u \ge K / 2$ or $b K_v \ge K / 2$ forces the universal exponential bound
$$(2^S - 3^K) \cdot 2^{\lfloor K/2 \rfloor} \;<\; 2^S.$$
By Theorem 12.1(2) (unconditional $K \ge 94$), Zone 1 ($94 \le K \le 301{,}738$) is eliminated by our certified convergent pair $(p_{13}/q_{13}, p_{12}/q_{12})$ from Monograph 9, while Zone 2 ($K \ge 301{,}739$) directly contradicts `LMN1995_GeneralBound` since $\mathrm{lmnBitBound}(K) + 1 < K / 2$ for all $K \ge 301{,}739$. $\square$

---

## 2. Renormalized $r$-Block Simons–de Weger Theory (Arbitrary Unbounded Ordinary $m$)

Now consider ANY straddling Stern–Brocot pair $(u, v)$ ($2^{S_u} < 3^{K_u}$ and $3^{K_v} < 2^{S_v}$) and ANY $r$-block $\{u, v\}$-cycle decomposing into $r$ alternating blocks $u^{a_0} v^{b_0} \cdots u^{a_{r-1}} v^{b_{r-1}}$ ($a_i, b_i \ge 1$) with block-starts $y_0, y_1, \dots, y_{r-1}$ staying above the positive fixed point $x_v = B(v) / D_2$ (where $D_1 = 3^{K_u} - 2^{S_u} > 0$, $D_2 = 2^{S_v} - 3^{K_v} > 0$, $\Delta = B(u) D_2 + B(v) D_1 = 2^\alpha 3^\beta$). Set the renormalized coordinate:

$$W_i \;=\; D_1\, y_i + B(u).$$

### Theorem 18.2 (Renormalized $2$-Adic Lock, Exponential Height Amplification & Product Bound)

*Lean 4 verification:* [`theorem_18_2_renormalized_block_step`](../lean/CollatzResearch/Doc18SternBrocotRenormalization.lean), [`theorem_18_2_renormalized_height_bound`](../lean/CollatzResearch/Doc18SternBrocotRenormalization.lean), [`theorem_18_2_renormalized_product_bound`](../lean/CollatzResearch/Doc18SternBrocotRenormalization.lean)

For EVERY straddling Stern–Brocot pair $(u, v)$ and EVERY $r$-block $\{u, v\}$-cycle (`IsSBBlockChain u v blocks y0 y0`, $A = \sum a_i$, $B = \sum b_i$, $K = A K_u + B K_v$, $S = A S_u + B S_v$) with minimum block-start $y_{\min}$ ($B(v) < D_2 y_{\min}$, $W_{\min} = D_1 y_{\min} + B(u)$):

1. **Exact Renormalized $2$-Adic Valuation Lock:** At every block $i$,
   $$2^{a_i S_u} \;\mid\; W_i \qquad \Longrightarrow \qquad 2^{a_i S_u} \;\le\; W_i.$$
2. **Exact Renormalized Exponential Height Bound:** Whenever $1 \le p \le q$ satisfies $3^{p K_u} \le 2^{q S_u}$ (noting that $\rho(u) = \frac{K_u \log_2 3}{S_u} \to 1^+$ exponentially fast along convergents of $\log_2 3$!), every transition obeys $W_{i+1}^p < W_i^q$, telescoping to:
   $$2^{p^{r - 1} (A S_u)} \;\le\; W_0^{\mathrm{heightExp}(p, q, r)}.$$
3. **Exact Renormalized Product Bound:**
   $$2^S \cdot \big(D_2 W_{\min} - \Delta\big)^r \;<\; 3^K \cdot \big(D_2 W_{\min}\big)^r.$$

**Remark (Why Deeper Stern–Brocot Pairs Yield Dramatically Larger $r$):** Because $\rho(u) = \frac{K_u \log_2 3}{S_u} \to 1^+$, the required ratio $q / p = (p + 1) / p$ satisfies $p \approx 1 / (\rho(u) - 1) \to \infty$! Consequently the height amplification factor $(1 + 1/p)^r \approx e^{r/p}$ stays $O(1)$ all the way up to **$r = O(p)$**, growing from $r \le 77$ at depth 0 (`u=(1,1)`) to **$r \le 4{,}000$** at depth 6 (`u=(12,19)`)!

---

## 3. Universal Fixed-$r$ Finiteness & Concrete Unbounded-$m$ Exclusions up to $r \le 4{,}000$

### Theorem 18.3 (Universal Fixed-$r$ Finiteness at Every Stern–Brocot Depth & Concrete Exclusions up to $r \le 4{,}000$)

*Lean 4 verification:* [`theorem_18_3_universal_fixed_r_bound`](../lean/CollatzResearch/Doc18SternBrocotRenormalization.lean), [`theorem_18_3_sb_23_12_le_187`](../lean/CollatzResearch/Doc18SternBrocotRenormalization.lean), [`theorem_18_3_sb_23_35_le_170`](../lean/CollatzResearch/Doc18SternBrocotRenormalization.lean), [`theorem_18_3_sb_711_58_le_990`](../lean/CollatzResearch/Doc18SternBrocotRenormalization.lean), [`theorem_18_3_sb_1219_58_le_4000`](../lean/CollatzResearch/Doc18SternBrocotRenormalization.lean)

1. **Universal Fixed-$r$ Finiteness at Every Stern–Brocot Depth:** Under `LMN1995_GeneralBound`, for EVERY straddling Stern–Brocot pair $(u, v)$ at arbitrary depth $d \ge 0$ and EVERY fixed $r \ge 1$, every $r$-block $\{u, v\}$-cycle satisfies:
   $$p^{r - 1} (A S_u) \;<\; \big(\mathrm{lmnBitBound}(K) + \lfloor \log_2(r \Delta) \rfloor + 2\big) \cdot \mathrm{heightExp}(p, q, r),$$
   bounding $K$ explicitly (and hence leaving at most finitely many cycles) at every depth of the infinite Stern–Brocot tree.
2. **Concrete Unbounded-$m$ Exclusions under `LMN1995_GeneralBound` + Barina 2021 ($2^{68} \le t_{\min}$):** Reusing Hercher's $K \ge 72{,}057{,}431{,}991$ lower bound (Theorem 13.2(2)), exact unimodular lower bounds on $A = \sum a_i$, and 192-bit certified traces (`pow3_770_lt_pow2_1221`, `pow3_6000_lt_pow2_9519`, `four_mul_111_pow_110_lt`, `four_mul_501_pow_500_lt`), NO non-trivial Collatz cycle (of ANY unbounded ordinary $m$!) can decompose into $1 \le r \le r_{\max}$ blocks over:

| Stern–Brocot Pair $(u, v)$ | Depth | $(K_u, S_u)$ / $(K_v, S_v)$ | $\Delta = 2^\alpha 3^\beta$ | Optimal $p$ | Excluded Block Count | Margin Ratio |
|---|---|---|---|---|---|---|
| `sb_2_3`, `sb_1_2` | 2 | $(2,3)$ / $(1,2)$ | $6$ | $17$ | **$1 \le r \le 187$** | $1.906\times$ |
| `sb_2_3`, `sb_3_5` | 3 | $(2,3)$ / $(3,5)$ | $48$ | $17$ | **$1 \le r \le 170$** | $3.096\times$ |
| `sb_7_11`, `sb_5_8` | 5 | $(7,11)$ / $(5,8)$ | $93{,}312$ | $110$ | **$1 \le r \le 990$** | $1.479\times$ |
| `sb_12_19`, `sb_5_8` | 6 | $(12,19)$ / $(5,8)$ | $22{,}674{,}816$ | $500$ | **$1 \le r \le 4{,}000$** | $1.545\times$ |

Reproducible via `PYTHONPATH=src python3 -m collatz_research.cli renorm` or `experiments/frontier_study.py renorm`.
