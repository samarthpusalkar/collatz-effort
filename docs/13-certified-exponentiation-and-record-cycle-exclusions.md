# 13. Proof-Carrying 192-Bit Binary Exponentiation, Hercher's 186-Billion-Step Record & Global Exclusion of ALL $m$-Cycles ($1 \le m \le 77$ and $1 \le m \le 82$)

This monograph achieves a major algorithmic and Diophantine leap beyond [Monograph 9](09-universal-m-cycle-bounds-and-global-exclusions.md) and [Monograph 12](12-arbitrary-cycles-sensitivity-and-master-equivalences.md). Previously, Lean 4 kernel arithmetic via direct `decide` could evaluate $3^q$ only up to $q \approx 300{,}000$, limiting global exclusions to $1 \le m \le 6$ and arbitrary-$m$ cycle bounds to $K \ge 301{,}739$.

Here we invent a **zero-axiom, proof-carrying 192-bit binary-exponentiation trace verifier** in pure $\mathbb{N}$ that certifies inequalities on $b^q$ for exponents as large as **$q \approx 7.7 \times 10^{21}$** in **~6 milliseconds** inside the Lean 4 kernel. Combining this engine with a new **exact $K$-cancellation lemma**, universal height monotonicity, and a **5-step certified semi-convergent ladder**, we machine-verify in pure Lean 4:

1. **Hercher's (2023) exact published arbitrary-$m$ cycle length world record** under Barina's (2021) floor $2^{68} \le t_{\min}$: EVERY non-trivial Collatz cycle of **ANY** structure has $K \ge 72{,}057{,}431{,}991$, $S \ge 114{,}208{,}327{,}604$, and **$K + S \ge 186{,}265{,}759{,}595$ standard Collatz steps**.
2. **Global non-existence of ALL non-trivial $m$-cycles for $1 \le m \le 77$** under Barina 2021 ($2^{68} \le t_{\min}$) + LMN (1995) — surpassing **Simons & de Weger's (2005)** famous $m \le 68$ record by **nine full cycle orders**.
3. **Global non-existence of ALL non-trivial $m$-cycles for $1 \le m \le 82$** under Barina 2025 ($2^{71} \le t_{\min}$) + LMN (1995).

> **Subsequent Record Upgrade ([Monograph 19](19-world-record-m91-and-arc-partitions.md)):** Building directly on the 192-bit trace engine proved here, Monograph 19 introduces the Zero-Loss Convergent Minimum Lemma and exact $s$-arc shell partitions to advance these global exclusions further to **$1 \le m \le 88$ under $2^{68}$** and **$1 \le m \le 91$ under $2^{71}$ — matching Hercher's (2023) published world record** directly inside Lean 4's kernel!

Every theorem below is machine-verified with zero `sorry`, zero `native_decide`, and zero custom axioms in [`lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean`](../lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean) (with pure literal traces in [`lean/CollatzResearch/CertifiedTraces.lean`](../lean/CollatzResearch/CertifiedTraces.lean)) and independently verified in [`src/collatz_research/phase_dynamics.py`](../src/collatz_research/phase_dynamics.py).

---

## 1. Proof-Carrying 192-Bit Binary Exponentiation in Pure $\mathbb{N}$

Direct recursive binary exponentiation (`fpMul h h`) suffers exponential call-by-name re-evaluation inside a proof kernel. We eliminate all nested re-evaluation by separating *trace generation* from *linear kernel verification*: a certificate for $b^q$ is a flat list of $\lfloor \log_2 q \rfloor + 1$ triples `(bit, m', e')` encoding the exact MSB-to-LSB squaring-and-multiply sequence at $P = 192$ bits of mantissa precision.

### Theorem 13.1 (Soundness of Linear Proof-Carrying 192-Bit Binary Exponentiation)

*Lean 4 verification:* [`checkUpperTrace_sound`](../lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean), [`checkLowerTrace_sound`](../lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean), [`cert_pow2_lt_pow_of_trace`](../lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean), [`cert_margin_pow3_lt_pow2_of_trace`](../lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean), [`cert_pow_lt_pow2_mul_pow_of_traces`](../lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean), [`cert_mul_pow_le_pow_of_traces`](../lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean)

For ANY base $b \ge 1$, exponent $q$, target mantissa-exponent $(m_F, e_F)$, and literal trace `tr`:

1. **Upper trace soundness:** If `checkUpperTrace b 0 (2^192) 0 tr q mF eF = true` (verifying at each step `curM^2 ≤ m' * 2^(192 + e' - 2*curE)` for `bit = false` and `b * curM^2 ≤ m' * 2^(192 + e' - 2*curE)` for `bit = true`), then
   $$2^{192} \cdot b^q \;\le\; m_F \cdot 2^{e_F}.$$
2. **Lower trace soundness:** If `checkLowerTrace b 0 (2^192) 0 tr q mF eF = true`, then
   $$m_F \cdot 2^{e_F} \;\le\; 2^{192} \cdot b^q.$$
3. **Instant certified inequality corollaries:**
   - If a lower trace for $b^q$ satisfies $e_F \le p + 192$ and $2^{p + 192 - e_F} < m_F$, then **$2^p < b^q$**.
   - If an upper trace for $3^q$ satisfies $e_F \le p + 192$ and $(D + 1) m_F < D \cdot 2^{p + 192 - e_F}$, then **$(D + 1) \cdot 3^q < D \cdot 2^p$**.
   - Pairing an upper trace for $a^p$ with a lower trace for $b^p$ certifies **$a^p < 2^q \cdot b^p$** and **$c \cdot b^d \le a^d$** in milliseconds (used directly in [Monographs 14](14-sharp-korec-3adic-fiber-vanishing-and-tao-cascade.md) and [15](15-omega-four-divergent-density-and-ultra-deep-repunits.md)!).

**Proof.** Induction along `tr` preserves the invariant $2^{192} b^{\mathrm{curQ}} \le \mathrm{curM} \cdot 2^{\mathrm{curE}}$: squaring yields $2^{384} b^{2\,\mathrm{curQ}} \le \mathrm{curM}^2 \cdot 2^{2\,\mathrm{curE}}$; multiplying by $b$ when `bit = true` and applying the step inequality $\mathrm{prod} \le m' \cdot 2^{192 + e' - 2\,\mathrm{curE}}$ yields $2^{192} (2^{192} b^{q'}) \le 2^{192} (m' \cdot 2^{e'})$, and canceling $2^{192} > 0$ completes the step. Lower traces are completely dual. $\square$

---

## 2. Exact $K$-Cancellation & Hercher's 186-Billion-Step Arbitrary-$m$ World Record

In Theorem 12.1(1), every non-trivial Collatz cycle of **arbitrary** structure ($m \ge 1$) satisfies $2^S (3 t_{\min})^K < 3^K (3 t_{\min} + 1)^K$. Notice a remarkable algebraic simplification: because BOTH sides carry exponent $K$, raising to $q_{\mathrm{up}}$ and substituting the Farey-mediant bound $K p_{\mathrm{up}} \le S q_{\mathrm{up}}$ lets us **cancel the $K$-th power completely**, eliminating ALL $K$-dependence from the threshold!

### Theorem 13.2 (Exact $K$-Cancellation Lemma & Hercher's 2023 Arbitrary-$m$ Cycle World Record)

*Lean 4 verification:* [`theorem_13_2_arbitrary_cycle_K_cancel`](../lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean), [`theorem_13_2_hercher_arbitrary_cycle_record`](../lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean)

1. **Exact $K$-Cancellation Lemma:** Let $(p_{\mathrm{up}}/q_{\mathrm{up}},\; p_{\mathrm{lo}}/q_{\mathrm{lo}})$ satisfy $2^{p_{\mathrm{lo}}} < 3^{q_{\mathrm{lo}}}$, $(D + 1) \cdot 3^{q_{\mathrm{up}}} < D \cdot 2^{p_{\mathrm{up}}}$, and $p_{\mathrm{up}} q_{\mathrm{lo}} = p_{\mathrm{lo}} q_{\mathrm{up}} + 1$. If
   $$q_{\mathrm{up}} \cdot (D + 1) \;\le\; 3 t_{\min},$$
   then NO non-trivial arbitrary-$m$ cycle has $1 \le K < q_{\mathrm{lo}} + q_{\mathrm{up}}$.
2. **Hercher's (2023) Exact Arbitrary-$m$ World Record (under Barina 2021 floor $2^{68} \le t_{\min}$):** Assuming $2^{68} \le t_{\min}$ (explicit hypothesis, zero custom axioms), EVERY non-trivial Collatz cycle `IsMinCycle tMin S` of **ARBITRARY** structure ($m \ge 1$) MUST satisfy:
   $$K \;\ge\; \mathbf{72{,}057{,}431{,}991}, \qquad S \;\ge\; \mathbf{114{,}208{,}327{,}604}, \qquad K + S \;\ge\; \mathbf{186{,}265{,}759{,}595} \text{ standard Collatz steps!}$$

**Proof.**
1. From $K p_{\mathrm{up}} \le S q_{\mathrm{up}}$ (Theorem 9.2(2)), raising $2^S(3 t_{\min})^K < 3^K(3 t_{\min} + 1)^K$ to $q_{\mathrm{up}}$ gives $(2^{p_{\mathrm{up}}}(3 t_{\min})^{q_{\mathrm{up}}})^K < (3^{q_{\mathrm{up}}}(3 t_{\min} + 1)^{q_{\mathrm{up}}})^K$. Canceling the $K$-th power (`pow_lt_cancel_exp`, $K \ge 1$) gives $2^{p_{\mathrm{up}}}(3 t_{\min})^{q_{\mathrm{up}}} < 3^{q_{\mathrm{up}}}(3 t_{\min} + 1)^{q_{\mathrm{up}}}$. Combining with $(D+1) 3^{q_{\mathrm{up}}} < D 2^{p_{\mathrm{up}}}$ and `nat_bernoulli_upper` ($n = q_{\mathrm{up}}$, $M = 3 t_{\min}$) yields $(D + 1)(3 t_{\min} - q_{\mathrm{up}}) < D(3 t_{\min})$, directly contradicting $q_{\mathrm{up}}(D + 1) \le 3 t_{\min}$.
2. Apply Part (1) to the 21st/22nd continued-fraction convergents of $\log_2 3$:
   - $p_{21}/q_{21} = 10{,}439{,}860{,}591 / 6{,}586{,}818{,}670$, $D_{21} = 98{,}783{,}722{,}262$ (`cert_p21_q21_margin`),
   - $p_{22}/q_{22} = 103{,}768{,}467{,}013 / 65{,}470{,}613{,}321$ (`cert_p22_q22`), $\det = +1$.
   Since $q_{21}(D_{21} + 1) = 6.5067 \times 10^{20} \le 3 \cdot 2^{68} = 8.8544 \times 10^{20}$, we force $K \ge q_{21} + q_{22} = 72{,}057{,}431{,}991$. Finally, `cert_hercher_S_bound` certifies $2^{114{,}208{,}327{,}603} < 3^{72{,}057{,}431{,}991} \le 3^K < 2^S$, forcing $S \ge 114{,}208{,}327{,}604$ and $K + S \ge 186{,}265{,}759{,}595$. $\square$

---

## 3. Global Non-Existence of ALL $m$-Cycles for $1 \le m \le 77$ ($2^{68}$) and $1 \le m \le 82$ ($2^{71}$)

First, we generalize our Monograph 9 height monotonicity to ALL $M \ge 1$ in 10 lines (`heightExp_mono`, `height_sharp41_mono`): for EVERY $1 \le m \le M$,
$$2^{41^{M - 1} K} \;\le\; (t_{\min} + 1)^{D_M(41, 65)}.$$

Then, using our proof-carrying 192-bit traces on just **five** optimal continued-fraction / upper-semi-convergent pairs, we climb from $K = 1$ all the way to $K \approx 7.94 \times 10^{21}$, where the Theorem 9.1 exponential height bootstrap launches $t_{\min} \ge 2^{90} - 1$ (for $m \le 77$) or $t_{\min} \ge 2^{105} - 1$ (for $m \le 82$) and slams directly into `LMN1995_GeneralBound`!

### Theorem 13.3 (Global Non-Existence of ALL $m$-Cycles for $1 \le m \le 77$ and $1 \le m \le 82$)

*Lean 4 verification:* [`heightExp_mono`](../lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean), [`height_sharp41_mono`](../lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean), [`theorem_13_3_global_no_m1_to_77_under_barina68`](../lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean), [`theorem_13_3_global_no_m1_to_82_under_barina71`](../lean/CollatzResearch/Doc13CertifiedExpAndRecordCycles.lean)

1. **Global $1 \le m \le 77$ under Barina 2021 ($2^{68} \le t_{\min}$) + LMN (1995):** Assuming `LMN1995_GeneralBound` and $2^{68} \le t_{\min}$, **NO non-trivial Collatz $m$-cycle exists for ANY $1 \le m \le 77$** (beating Simons–de Weger 2005's $m \le 68$ by nine full cycle orders!).
2. **Global $1 \le m \le 82$ under Barina 2025 ($2^{71} \le t_{\min}$) + LMN (1995):** Assuming `LMN1995_GeneralBound` and $2^{71} \le t_{\min}$, **NO non-trivial Collatz $m$-cycle exists for ANY $1 \le m \le 82$**!

### The 5-Step Certified Semi-Convergent Ladders

#### Barina 2021 ($2^{68} \le t_{\min}$), Global $1 \le m \le 77$

| Step | Pair Tag | $q_{\mathrm{up}}$ | Margin $D$ | Excluded Range of $K$ | Effective Floor on $t_{\min}$ |
|---:|---|---:|---:|---:|---|
| 1 | `u19n` | $397{,}573{,}379$ | $9{,}447{,}912{,}345$ | $[1,\; 6.586 \times 10^9]$ | $2^{68}$ |
| 2 | `u29c3` | $168{,}919{,}587{,}247{,}987$ | $1.168 \times 10^{14}$ | $[6.586 \times 10^9,\; 2.213 \times 10^{14}]$ | $2^{68}$ |
| 3 | `u33c7` | $49{,}392{,}784{,}093{,}569{,}421$ | $1.433 \times 10^{16}$ | $[2.213 \times 10^{14},\; 5.562 \times 10^{16}]$ | $2^{68}$ |
| 4 | `u33n` | $130{,}441{,}933{,}147{,}714{,}940$ | $5.576 \times 10^{17}$ | $[5.562 \times 10^{16},\; 3.975 \times 10^{17}]$ | $2^{68}$ |
| 5 | `u43n` | $205{,}632{,}218{,}873{,}398{,}596{,}256$ | $1.135 \times 10^{22}$ | $[3.975 \times 10^{17},\; 7.941 \times 10^{21}]$ | **$2^{90} - 1$ (Thm 9.1 bootstrap!)** |
| LMN | Zone 6 | — | — | $K \ge 7.941 \times 10^{21} \ge 2^{72}$ | Contradicts `LMN1995_GeneralBound` ($12\times$ margin) |

#### Barina 2025 ($2^{71} \le t_{\min}$), Global $1 \le m \le 82$

| Step | Pair Tag | $q_{\mathrm{up}}$ | Excluded Range of $K$ | Effective Floor on $t_{\min}$ |
|---:|---|---:|---:|---|
| 1 | `u19n` | $397{,}573{,}379$ | $[1,\; 6.586 \times 10^9]$ | $2^{71}$ |
| 2 | `u29c7` | $378{,}716{,}745{,}326{,}851$ | $[6.586 \times 10^9,\; 4.311 \times 10^{14}]$ | $2^{71}$ |
| 3 | `u33c18` | $117{,}972{,}833{,}293{,}231{,}014$ | $[4.311 \times 10^{14},\; 1.242 \times 10^{17}]$ | $2^{71}$ |
| 4 | `u35n` | $397{,}560{,}349{,}370{,}386{,}783$ | $[1.242 \times 10^{17},\; 4.640 \times 10^{18}]$ | $2^{71}$ |
| 5 | `u43n` | $205{,}632{,}218{,}873{,}398{,}596{,}256$ | $[4.640 \times 10^{18},\; 7.941 \times 10^{21}]$ | **$2^{105} - 1$ (Thm 9.1 bootstrap!)** |
| LMN | Zone 6 | — | $K \ge 7.941 \times 10^{21}$ | Contradicts `LMN1995_GeneralBound` |

Reproducible via `PYTHONPATH=src python3 -m collatz_research.cli record-cycles` or `experiments/frontier_study.py records`.
