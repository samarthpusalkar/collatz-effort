import CollatzResearch.Basic
import CollatzResearch.Doc06LatticePhaseErgodicity
import CollatzResearch.Doc09HigherMCycles
import CollatzResearch.Doc12ArbitraryCyclesAndEquivalences
import CollatzResearch.Doc13CertifiedExpAndRecordCycles
import CollatzResearch.Doc16CycleArithmeticAndDivisibility
import CollatzResearch.Doc17SternBrocotChristoffel
import CollatzResearch.CertifiedTraces2

/-!
# Monograph 18: Stern–Brocot Renormalization — Generalized Steiner 2-Block Non-Existence ($u^a v^b$) & Renormalized $r$-Block Exclusions (Unbounded Ordinary $m \to \infty$)

Formal pure Lean 4 proofs (zero `sorry`, zero `native_decide`, zero custom axioms) lifting
Steiner's 1-cycle theorem and the Simons–de Weger $m$-cycle method from depth 0 (`u = [true], v = [false]`)
to EVERY depth of the infinite Stern–Brocot tree — ruling out exponentially large families of
**unbounded-$m$** Collatz cycles:

- **Theorem 18.1 (Generalized Steiner / Stern–Brocot 2-Block Non-Existence $w = u^a v^b$ — Arbitrary Unbounded $m$, ZERO Barina Needed!):**
  For EVERY Stern–Brocot neighbor pair `IsSternBrocotPair u v` at arbitrary depth `d ≥ 0` and ALL `a, b ≥ 1`:
  (a) **Exact Two-Way Quotient-Divisibility Lock (100% Unconditional):**
      Setting `w = repeatWord a u ++ repeatWord b v`, `K = wordK w`, `S = wordS w`, if `3^K < 2^S`
      and `(2^S - 3^K) ∣ wordB w`, then:
      `2^S - 3^K ∣ wordDNat (a * wordK u) (a * wordS u)` AND
      `2^S - 3^K ∣ wordDNat (b * wordK v) (b * wordS v)`!
  (b) **Same-Sign Case (`wordD u > 0 ∧ wordD v > 0`, 100% Unconditional — ZERO Baker, ZERO Barina!):**
      NO positive integer cycle can ever have parity word `rotWord r (u^a v^b)`!
  (c) **Straddling Case (`wordD u < 0 ∧ wordD v > 0`, ZERO Barina Needed!):**
      Under `LMN1995_GeneralBound` ALONE (no computational verification floor needed!),
      NO non-trivial positive integer cycle `IsMinCycle tMin S` (`2 ≤ tMin`) can EVER have parity
      word `rotWord r (repeatWord a u ++ repeatWord b v)` across the ENTIRE infinite Stern–Brocot tree!

- **Theorem 18.2 (Stern–Brocot Renormalized $r$-Block $2$-Adic Lock, Exponential Height & Product Bounds — Unbounded Ordinary $m \to \infty$):**
  For ANY straddling Stern–Brocot pair `(u, v)` (`2^(S_u) < 3^(K_u)` and `3^(K_v) < 2^(S_v)`) and
  ANY $r$-block `{u, v}`-cycle `IsSBBlockChain u v blocks y0 y0` staying above the positive fixed point
  `x_v = B_v / D_v` (`B_v < D_v * y_i`), setting `D1 = 3^K_u - 2^S_u`, `D2 = 2^S_v - 3^K_v`,
  `Δ = B_u * D2 + B_v * D1 = 2^α * 3^β`, and `W_i = D1 * y_i + B_u`:
  (a) **Exact Renormalized $2$-Adic Valuation Lock:** `2^(a_i * S_u) ∣ W_i`, hence `2^(a_i * S_u) ≤ W_i`.
  (b) **Exact Renormalized Height Amplification:** Whenever `3^(p * K_u) ≤ 2^(q * S_u)` (`1 ≤ p ≤ q`),
      `W_{i+1}^p < W_i^q` at every block transition, telescoping to
      **`2^(p^(r - 1) * (A * S_u)) ≤ W_min^(heightExp p q r)`** (where `A = ∑ a_i`).
  (c) **Exact Renormalized Product Bound:**
      **`2^S * (D2 * W_min - Δ)^r < 3^K * (D2 * W_min)^r`**!

- **Theorem 18.3 (Universal Fixed-$r$ Finiteness at Every Stern–Brocot Depth + Explicit Unbounded-$m$ Exclusions up to $r \le 4,000$!):**
  Under `LMN1995_GeneralBound` + Barina's computational floor `2^68 ≤ tMin` (reusing Hercher's
  `72,057,431,991 ≤ K` already verified in `Doc13`), NO non-trivial $r$-block `{u, v}`-cycle
  (of arbitrary unbounded ordinary `m`) exists over:
  - `u = (2, 3), v = (1, 2)` for ALL **`1 ≤ r ≤ 187`**,
  - `u = (2, 3), v = (3, 5)` for ALL **`1 ≤ r ≤ 170`**,
  - `u = (7, 11), v = (5, 8)` for ALL **`1 ≤ r ≤ 990`**,
  - `u = (12, 19), v = (5, 8)` for ALL **`1 ≤ r ≤ 4,000`**!
-/

namespace CollatzResearch

open CollatzResearch.Traces2

/-! ## Section 1: Certified 192-Bit Helper Lemmas from `CertifiedTraces2` -/

private theorem cert_pow_lt_pow2_of_trace {b p q mF eF : Nat} {tr : List (Bool × Nat × Nat)}
    (hchk : checkUpperTrace b 0 (2 ^ 192) 0 tr q mF eF = true)
    (hle : eF ≤ p + 192)
    (hcmp : mF < 2 ^ ((p + 192) - eF)) :
    b ^ q < 2 ^ p := by
  have hup := checkUpperTrace_sound hchk
  have hsum : (p + 192) - eF + eF = p + 192 := by omega
  have hscaled : 2 ^ 192 * b ^ q < 2 ^ 192 * 2 ^ p := by
    calc 2 ^ 192 * b ^ q
        ≤ mF * 2 ^ eF := hup
      _ < 2 ^ ((p + 192) - eF) * 2 ^ eF := Nat.mul_lt_mul_of_pos_right hcmp (Nat.two_pow_pos eF)
      _ = 2 ^ (p + 192) := by rw [← Nat.pow_add, hsum]
      _ = 2 ^ 192 * 2 ^ p := by rw [Nat.pow_add]; ac_rfl
  exact Nat.lt_of_mul_lt_mul_left hscaled

private theorem cert_c1_pow_lt_c2_pow_of_traces {c1 a c2 b d m1 e1 m2 e2 : Nat}
    {tr1 tr2 : List (Bool × Nat × Nat)}
    (h1 : checkUpperTrace a 0 (2 ^ 192) 0 tr1 d m1 e1 = true)
    (h2 : checkLowerTrace b 0 (2 ^ 192) 0 tr2 d m2 e2 = true)
    (hle : e2 ≤ e1)
    (hcmp : c1 * m1 * 2 ^ (e1 - e2) < c2 * m2) :
    c1 * a ^ d < c2 * b ^ d := by
  have hup := checkUpperTrace_sound h1
  have hlo := checkLowerTrace_sound h2
  have hsum : (e1 - e2) + e2 = e1 := by omega
  have hpow : 2 ^ e1 = 2 ^ (e1 - e2) * 2 ^ e2 := by rw [← Nat.pow_add, hsum]
  have hscaled : 2 ^ 192 * (c1 * a ^ d) < 2 ^ 192 * (c2 * b ^ d) := by
    calc 2 ^ 192 * (c1 * a ^ d)
        = c1 * (2 ^ 192 * a ^ d) := by ac_rfl
      _ ≤ c1 * (m1 * 2 ^ e1) := Nat.mul_le_mul_left c1 hup
      _ = (c1 * m1 * 2 ^ (e1 - e2)) * 2 ^ e2 := by rw [hpow]; ac_rfl
      _ < (c2 * m2) * 2 ^ e2 := Nat.mul_lt_mul_of_pos_right hcmp (Nat.two_pow_pos e2)
      _ = c2 * (m2 * 2 ^ e2) := by ac_rfl
      _ ≤ c2 * (2 ^ 192 * b ^ d) := Nat.mul_le_mul_left c2 hlo
      _ = 2 ^ 192 * (c2 * b ^ d) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left hscaled

/-- Certified `3^306 < 2^485` (used in both Monograph 18 and Monograph 19!). -/
theorem pow3_306_lt_pow2_485 : 3 ^ 306 < 2 ^ 485 :=
  cert_pow_lt_pow2_of_trace (tr := tr_p3_306_up) (mF := m_p3_306_up) (eF := e_p3_306_up)
    (by decide) (by decide) (by decide)

theorem pow3_770_lt_pow2_1221 : 3 ^ 770 < 2 ^ 1221 :=
  cert_pow_lt_pow2_of_trace (tr := tr_p3_770_up) (mF := m_p3_770_up) (eF := e_p3_770_up)
    (by decide) (by decide) (by decide)

theorem pow3_6000_lt_pow2_9519 : 3 ^ 6000 < 2 ^ 9519 :=
  cert_pow_lt_pow2_of_trace (tr := tr_p3_6000_up) (mF := m_p3_6000_up) (eF := e_p3_6000_up)
    (by decide) (by decide) (by decide)

theorem four_mul_111_pow_110_lt : 4 * 111 ^ 110 < 11 * 110 ^ 110 :=
  cert_c1_pow_lt_c2_pow_of_traces (tr1 := tr_p111_110_up) (tr2 := tr_p110_110_lo)
    (m1 := m_p111_110_up) (e1 := e_p111_110_up) (m2 := m_p110_110_lo) (e2 := e_p110_110_lo)
    (by decide) (by decide) (by decide) (by decide)

theorem four_mul_501_pow_500_lt : 4 * 501 ^ 500 < 11 * 500 ^ 500 :=
  cert_c1_pow_lt_c2_pow_of_traces (tr1 := tr_p501_500_up) (tr2 := tr_p500_500_lo)
    (m1 := m_p501_500_up) (e1 := e_p501_500_up) (m2 := m_p500_500_lo) (e2 := e_p500_500_lo)
    (by decide) (by decide) (by decide) (by decide)

/-! ## Section 2: Theorem 18.1 — Generalized Steiner / Stern–Brocot 2-Block Non-Existence (`u^a v^b`) -/

/-- Exact integer cross-identities for any two-block word `w = repeatWord a u ++ repeatWord b v`
over ANY Stern–Brocot pair `IsSternBrocotPair u v`! -/
theorem stern_brocot_two_block_identities {u v : List Bool} (hp : IsSternBrocotPair u v) (a b : Nat) :
    let w := repeatWord a u ++ repeatWord b v
    ∃ α β : Nat,
      wordD u * (wordD v * (wordB w : Int) - (wordB v : Int) * wordD w) =
        (2 : Int) ^ α * (3 : Int) ^ (β + b * wordK v) * wordD (repeatWord a u) ∧
      wordD v * ((wordB u : Int) * wordD w - wordD u * (wordB w : Int)) =
        (2 : Int) ^ (α + a * wordS u) * (3 : Int) ^ β * wordD (repeatWord b v) := by
  rcases theorem_17_1_stern_brocot_determinant hp with ⟨_, _, _, _, α, β, hBD⟩
  refine ⟨α, β, ?_, ?_⟩
  · -- First identity: expand B(w) and D(w) using `wordB_append`, `wordD_append`, and `wordB_repeatWord_identity`!
    rw [wordB_append, wordD_append, wordK_repeatWord, wordS_repeatWord]
    push_cast
    have hAu := wordB_repeatWord_identity a u
    have hBv := wordB_repeatWord_identity b v
    have hpow3 : (3 : Int) ^ (β + b * wordK v) = (3 : Int) ^ β * (3 : Int) ^ (b * wordK v) :=
      Int.pow_add 3 β (b * wordK v)
    rw [hpow3]
    -- Expand LHS:
    -- wordD u * (wordD v * (3^(b*Kv)*B(u^a) + 2^(a*Su)*B(v^b)) - B(v) * (3^(b*Kv)*D(u^a) + 2^(a*Su)*D(v^b)))
    -- The `2^(a*Su)` term is `wordD u * 2^(a*Su) * (wordD v * B(v^b) - B(v) * D(v^b)) = 0` by `hBv`!
    -- The `3^(b*Kv)` term is `3^(b*Kv) * (wordD v * (wordD u * B(u^a)) - wordD u * B(v) * D(u^a))`
    --   = `3^(b*Kv) * (wordD v * B(u) - wordD u * B(v)) * D(u^a)` by `hAu`
    --   = `3^(b*Kv) * 2^α * 3^β * D(u^a)` by `hBD`!
    have hterm1 : wordD u * (wordD v * ((3 : Int) ^ (b * wordK v) * (wordB (repeatWord a u) : Int))) =
        (3 : Int) ^ (b * wordK v) * ((wordB u : Int) * wordD v * wordD (repeatWord a u)) := by
      calc wordD u * (wordD v * ((3 : Int) ^ (b * wordK v) * (wordB (repeatWord a u) : Int)))
          = (3 : Int) ^ (b * wordK v) * (wordD v * (wordD u * (wordB (repeatWord a u) : Int))) := by ac_rfl
        _ = (3 : Int) ^ (b * wordK v) * (wordD v * ((wordB u : Int) * wordD (repeatWord a u))) := by rw [hAu]
        _ = (3 : Int) ^ (b * wordK v) * ((wordB u : Int) * wordD v * wordD (repeatWord a u)) := by ac_rfl
    have hterm2 : wordD u * (wordD v * ((2 : Int) ^ (a * wordS u) * (wordB (repeatWord b v) : Int))) =
        wordD u * ((wordB v : Int) * ((2 : Int) ^ (a * wordS u) * wordD (repeatWord b v))) := by
      calc wordD u * (wordD v * ((2 : Int) ^ (a * wordS u) * (wordB (repeatWord b v) : Int)))
          = wordD u * ((2 : Int) ^ (a * wordS u) * (wordD v * (wordB (repeatWord b v) : Int))) := by ac_rfl
        _ = wordD u * ((2 : Int) ^ (a * wordS u) * ((wordB v : Int) * wordD (repeatWord b v))) := by rw [hBv]
        _ = wordD u * ((wordB v : Int) * ((2 : Int) ^ (a * wordS u) * wordD (repeatWord b v))) := by ac_rfl
    have hterm3 : wordD u * ((wordB v : Int) * ((3 : Int) ^ (b * wordK v) * wordD (repeatWord a u))) =
        (3 : Int) ^ (b * wordK v) * ((wordB v : Int) * wordD u * wordD (repeatWord a u)) := by ac_rfl
    have hRHS : (2 : Int) ^ α * ((3 : Int) ^ β * (3 : Int) ^ (b * wordK v)) * wordD (repeatWord a u) =
        (3 : Int) ^ (b * wordK v) * (((wordB u : Int) * wordD v - (wordB v : Int) * wordD u) * wordD (repeatWord a u)) := by
      rw [hBD]; ac_rfl
    rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, hterm1, hterm2, hterm3, hRHS,
      Int.sub_mul, Int.mul_sub]
    omega
  · -- Second identity: symmetric!
    rw [wordB_append, wordD_append, wordK_repeatWord, wordS_repeatWord]
    push_cast
    have hAu := wordB_repeatWord_identity a u
    have hBv := wordB_repeatWord_identity b v
    have hpow2 : (2 : Int) ^ (α + a * wordS u) = (2 : Int) ^ α * (2 : Int) ^ (a * wordS u) :=
      Int.pow_add 2 α (a * wordS u)
    rw [hpow2]
    have hterm1 : wordD v * ((wordB u : Int) * ((3 : Int) ^ (b * wordK v) * wordD (repeatWord a u))) =
        wordD v * (wordD u * ((3 : Int) ^ (b * wordK v) * (wordB (repeatWord a u) : Int))) := by
      calc wordD v * ((wordB u : Int) * ((3 : Int) ^ (b * wordK v) * wordD (repeatWord a u)))
          = wordD v * ((3 : Int) ^ (b * wordK v) * ((wordB u : Int) * wordD (repeatWord a u))) := by ac_rfl
        _ = wordD v * ((3 : Int) ^ (b * wordK v) * (wordD u * (wordB (repeatWord a u) : Int))) := by rw [← hAu]
        _ = wordD v * (wordD u * ((3 : Int) ^ (b * wordK v) * (wordB (repeatWord a u) : Int))) := by ac_rfl
    have hterm2 : wordD v * ((wordB u : Int) * ((2 : Int) ^ (a * wordS u) * wordD (repeatWord b v))) =
        (2 : Int) ^ (a * wordS u) * ((wordB u : Int) * wordD v * wordD (repeatWord b v)) := by ac_rfl
    have hterm3 : wordD v * (wordD u * ((2 : Int) ^ (a * wordS u) * (wordB (repeatWord b v) : Int))) =
        (2 : Int) ^ (a * wordS u) * ((wordB v : Int) * wordD u * wordD (repeatWord b v)) := by
      calc wordD v * (wordD u * ((2 : Int) ^ (a * wordS u) * (wordB (repeatWord b v) : Int)))
          = (2 : Int) ^ (a * wordS u) * (wordD u * (wordD v * (wordB (repeatWord b v) : Int))) := by ac_rfl
        _ = (2 : Int) ^ (a * wordS u) * (wordD u * ((wordB v : Int) * wordD (repeatWord b v))) := by rw [hBv]
        _ = (2 : Int) ^ (a * wordS u) * ((wordB v : Int) * wordD u * wordD (repeatWord b v)) := by ac_rfl
    have hRHS : (2 : Int) ^ α * (2 : Int) ^ (a * wordS u) * (3 : Int) ^ β * wordD (repeatWord b v) =
        (2 : Int) ^ (a * wordS u) * (((wordB u : Int) * wordD v - (wordB v : Int) * wordD u) * wordD (repeatWord b v)) := by
      rw [hBD]; ac_rfl
    rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, hterm1, hterm2, hterm3, hRHS,
      Int.sub_mul, Int.mul_sub]
    omega

/-- **Theorem 18.1(a) (Exact Two-Way Divisibility Lock for ALL Stern–Brocot 2-Block Words `u^a v^b`):**
Whenever `IsSternBrocotPair u v`, `1 ≤ a`, `1 ≤ b`, `w = repeatWord a u ++ repeatWord b v`,
`3^(wordK w) < 2^(wordS w)`, and `(2^(wordS w) - 3^(wordK w)) ∣ wordB w`, we have:
- `2^(wordS w) - 3^(wordK w) ∣ wordDNat (a * wordK u) (a * wordS u)`, AND
- `2^(wordS w) - 3^(wordK w) ∣ wordDNat (b * wordK v) (b * wordS v)`! -/
theorem theorem_18_1_two_block_divisibility_lock {u v : List Bool} (hp : IsSternBrocotPair u v)
    {a b : Nat} (ha : 1 ≤ a) (_hb : 1 ≤ b)
    (hlt : 3 ^ wordK (repeatWord a u ++ repeatWord b v) < 2 ^ wordS (repeatWord a u ++ repeatWord b v))
    (hdvd : 2 ^ wordS (repeatWord a u ++ repeatWord b v) - 3 ^ wordK (repeatWord a u ++ repeatWord b v) ∣
      wordB (repeatWord a u ++ repeatWord b v)) :
    let w := repeatWord a u ++ repeatWord b v
    let D := 2 ^ wordS w - 3 ^ wordK w
    D ∣ wordDNat (a * wordK u) (a * wordS u) ∧
    D ∣ wordDNat (b * wordK v) (b * wordS v) := by
  intro w D
  rcases theorem_17_1_stern_brocot_determinant hp with ⟨hKu, hSu, hSv, _, _⟩
  rcases stern_brocot_two_block_identities hp a b with ⟨α, β, hid1, hid2⟩
  have hKw1 : 1 ≤ wordK w := by
    show 1 ≤ wordK (repeatWord a u ++ repeatWord b v)
    rw [wordK_append, wordK_repeatWord]; exact Nat.le_trans (Nat.mul_pos ha hKu) (Nat.le_add_right _ _)
  have hSw1 : 1 ≤ wordS w := by
    show 1 ≤ wordS (repeatWord a u ++ repeatWord b v)
    rw [wordS_append, wordS_repeatWord]; exact Nat.le_trans (Nat.mul_pos ha hSu) (Nat.le_add_right _ _)
  have hD_eq : wordDNat (wordK w) (wordS w) = D := by
    unfold wordDNat
    have hle : 3 ^ wordK w ≤ 2 ^ wordS w := Nat.le_of_lt hlt
    simp [hle, D]
  have hD_int : wordD w = (D : Int) := by
    unfold wordD
    have hp2 : ((2 ^ wordS w : Nat) : Int) = (2 : Int) ^ wordS w := by simp
    have hp3 : ((3 ^ wordK w : Nat) : Int) = (3 : Int) ^ wordK w := by simp
    rw [← hp2, ← hp3]
    exact (Int.ofNat_sub (Nat.le_of_lt hlt)).symm
  have hD_dvd_Bw : (D : Int) ∣ (wordB w : Int) := Int.ofNat_dvd.mpr hdvd
  have hD_dvd_Dw : (D : Int) ∣ wordD w := by rw [hD_int]; exact Int.dvd_refl _
  have hcop2 : Nat.Coprime D 2 := by rw [← hD_eq]; exact wordDNat_coprime_two hSw1
  have hcop3 : Nat.Coprime D 3 := by rw [← hD_eq]; exact wordDNat_coprime_three hKw1
  constructor
  · -- Show `D ∣ wordDNat (a * wordK u) (a * wordS u)`
    have hD_dvd_rhs : (D : Int) ∣ (2 : Int) ^ α * (3 : Int) ^ (β + b * wordK v) * wordD (repeatWord a u) := by
      rw [← hid1]
      exact Int.dvd_mul_of_dvd_right (Int.dvd_sub (Int.dvd_mul_of_dvd_right hD_dvd_Bw)
        (Int.dvd_mul_of_dvd_right hD_dvd_Dw))
    have hD_dvd_abs : D ∣ ((2 : Int) ^ α * (3 : Int) ^ (β + b * wordK v) * wordD (repeatWord a u)).natAbs :=
      Int.ofNat_dvd_left.mp hD_dvd_rhs
    rw [Int.natAbs_mul, Int.natAbs_mul, wordD_natAbs, wordK_repeatWord, wordS_repeatWord] at hD_dvd_abs
    have hna2 : ((2 : Int) ^ α).natAbs = 2 ^ α := by
      have : (2 : Int) ^ α = ((2 ^ α : Nat) : Int) := by simp
      rw [this, Int.natAbs_natCast]
    have hna3 : ((3 : Int) ^ (β + b * wordK v)).natAbs = 3 ^ (β + b * wordK v) := by
      have : (3 : Int) ^ (β + b * wordK v) = ((3 ^ (β + b * wordK v) : Nat) : Int) := by simp
      rw [this, Int.natAbs_natCast]
    rw [hna2, hna3] at hD_dvd_abs
    have hcop_pow : Nat.Coprime D (2 ^ α * 3 ^ (β + b * wordK v)) :=
      (hcop2.pow_right α).mul_right (hcop3.pow_right _)
    exact hcop_pow.dvd_of_dvd_mul_left hD_dvd_abs
  · -- Show `D ∣ wordDNat (b * wordK v) (b * wordS v)`
    have hD_dvd_rhs : (D : Int) ∣ (2 : Int) ^ (α + a * wordS u) * (3 : Int) ^ β * wordD (repeatWord b v) := by
      rw [← hid2]
      exact Int.dvd_mul_of_dvd_right (Int.dvd_sub (Int.dvd_mul_of_dvd_right hD_dvd_Dw)
        (Int.dvd_mul_of_dvd_right hD_dvd_Bw))
    have hD_dvd_abs : D ∣ ((2 : Int) ^ (α + a * wordS u) * (3 : Int) ^ β * wordD (repeatWord b v)).natAbs :=
      Int.ofNat_dvd_left.mp hD_dvd_rhs
    rw [Int.natAbs_mul, Int.natAbs_mul, wordD_natAbs, wordK_repeatWord, wordS_repeatWord] at hD_dvd_abs
    have hna2 : ((2 : Int) ^ (α + a * wordS u)).natAbs = 2 ^ (α + a * wordS u) := by
      have : (2 : Int) ^ (α + a * wordS u) = ((2 ^ (α + a * wordS u) : Nat) : Int) := by simp
      rw [this, Int.natAbs_natCast]
    have hna3 : ((3 : Int) ^ β).natAbs = 3 ^ β := by
      have : (3 : Int) ^ β = ((3 ^ β : Nat) : Int) := by simp
      rw [this, Int.natAbs_natCast]
    rw [hna2, hna3] at hD_dvd_abs
    have hcop_pow : Nat.Coprime D (2 ^ (α + a * wordS u) * 3 ^ β) :=
      (hcop2.pow_right _).mul_right (hcop3.pow_right β)
    exact hcop_pow.dvd_of_dvd_mul_left hD_dvd_abs

/-- Helper: `3^K < 2^S` and `1 ≤ a` implies `3^(a*K) < 2^(a*S)` (and conversely!). -/
private theorem pow_mul_lt_of_lt {x y a : Nat} (ha : 1 ≤ a) (h : x < y) : x ^ a < y ^ a := by
  induction a with
  | zero => omega
  | succ a ih =>
    cases a with
    | zero => simpa using h
    | succ a' =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_lt (ih (by omega)) h

/-- **Theorem 18.1(b) (Unconditional Same-Sign Exclusion — ZERO Baker, ZERO Barina!):**
If BOTH `3^(wordK u) < 2^(wordS u)` AND `3^(wordK v) < 2^(wordS v)` for ANY Stern–Brocot pair `(u, v)`,
then for ALL `a, b ≥ 1`, `2^(wordS (u^a v^b)) - 3^(wordK (u^a v^b))` can NEVER divide `wordB (u^a v^b)`!
In particular, NO positive integer cycle of ANY `m` can have parity word `rotWord r (u^a v^b)`! -/
theorem theorem_18_1_same_sign_impossible {u v : List Bool} (hp : IsSternBrocotPair u v)
    {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hu_pos : 3 ^ wordK u < 2 ^ wordS u) (hv_pos : 3 ^ wordK v < 2 ^ wordS v)
    (hdvd : 2 ^ wordS (repeatWord a u ++ repeatWord b v) - 3 ^ wordK (repeatWord a u ++ repeatWord b v) ∣
      wordB (repeatWord a u ++ repeatWord b v)) : False := by
  let w := repeatWord a u ++ repeatWord b v
  have hau : 3 ^ (a * wordK u) < 2 ^ (a * wordS u) := by
    rw [Nat.mul_comm a (wordK u), Nat.mul_comm a (wordS u), Nat.pow_mul, Nat.pow_mul]
    exact pow_mul_lt_of_lt ha hu_pos
  have hbv : 3 ^ (b * wordK v) < 2 ^ (b * wordS v) := by
    rw [Nat.mul_comm b (wordK v), Nat.mul_comm b (wordS v), Nat.pow_mul, Nat.pow_mul]
    exact pow_mul_lt_of_lt hb hv_pos
  have hlt : 3 ^ wordK w < 2 ^ wordS w := by
    show 3 ^ wordK (repeatWord a u ++ repeatWord b v) < 2 ^ wordS (repeatWord a u ++ repeatWord b v)
    rw [wordK_append, wordS_append, wordK_repeatWord, wordK_repeatWord, wordS_repeatWord, wordS_repeatWord,
      Nat.pow_add, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hau hbv
  rcases theorem_18_1_two_block_divisibility_lock hp ha hb hlt hdvd with ⟨hdvd_u, _⟩
  have hDu_pos : 0 < wordDNat (a * wordK u) (a * wordS u) := by
    unfold wordDNat
    have hle : 3 ^ (a * wordK u) ≤ 2 ^ (a * wordS u) := Nat.le_of_lt hau
    simp [hle]; omega
  have hD_le : 2 ^ wordS w - 3 ^ wordK w ≤ wordDNat (a * wordK u) (a * wordS u) :=
    Nat.le_of_dvd hDu_pos hdvd_u
  -- Yet `D(w) = 3^(b*Kv) * D(u^a) + 2^(a*Su) * D(v^b) > D(u^a)` strictly!
  have hDw_eq : wordD w = (3 : Int) ^ (b * wordK v) * wordD (repeatWord a u) +
      (2 : Int) ^ (a * wordS u) * wordD (repeatWord b v) := by
    show wordD (repeatWord a u ++ repeatWord b v) = _
    rw [wordD_append, wordK_repeatWord, wordS_repeatWord]
  have hDu_eq : wordDNat (a * wordK u) (a * wordS u) = 2 ^ (a * wordS u) - 3 ^ (a * wordK u) := by
    unfold wordDNat; simp [Nat.le_of_lt hau]
  have h1 : (2 ^ (a * wordS u) - 3 ^ (a * wordK u)) * 3 ^ (b * wordK v) +
      2 ^ (a * wordS u) * (2 ^ (b * wordS v) - 3 ^ (b * wordK v)) =
      2 ^ wordS w - 3 ^ wordK w := by
    have hKw : wordK w = a * wordK u + b * wordK v := by
      show wordK (repeatWord a u ++ repeatWord b v) = _
      rw [wordK_append, wordK_repeatWord, wordK_repeatWord]
    have hSw : wordS w = a * wordS u + b * wordS v := by
      show wordS (repeatWord a u ++ repeatWord b v) = _
      rw [wordS_append, wordS_repeatWord, wordS_repeatWord]
    rw [hKw, hSw, Nat.pow_add, Nat.pow_add, Nat.sub_mul, Nat.mul_sub]
    have hle1 : 3 ^ (a * wordK u) * 3 ^ (b * wordK v) ≤ 2 ^ (a * wordS u) * 3 ^ (b * wordK v) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hau)
    have hle2 : 2 ^ (a * wordS u) * 3 ^ (b * wordK v) ≤ 2 ^ (a * wordS u) * 2 ^ (b * wordS v) :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hbv)
    omega
  have hterm1 : 2 ^ (a * wordS u) - 3 ^ (a * wordK u) ≤
      (2 ^ (a * wordS u) - 3 ^ (a * wordK u)) * 3 ^ (b * wordK v) :=
    Nat.le_mul_of_pos_right _ (pow_three_pos _)
  have hterm2 : 1 ≤ 2 ^ (a * wordS u) * (2 ^ (b * wordS v) - 3 ^ (b * wordK v)) :=
    Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  rw [hDu_eq] at hD_le
  omega

/-- Pure-`Nat` growth lemma: for EVERY `n ≥ 18`, `(107 * (n + 3)^2) / 4 + 2 < 2^(n - 1)`. -/
private theorem lmn_quad_lt_half_pow2 : ∀ n, 18 ≤ n → (107 * (n + 3) * (n + 3)) / 4 + 2 < 2 ^ (n - 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h18 : n = 17
    · subst h18; decide
    · have hih := ih (by omega)
      have hpow : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
        have h1 : n + 1 - 1 = (n - 1) + 1 := by omega
        rw [h1, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      -- Need `107*(n+4)^2 / 4 + 2 < 2 * (107*(n+3)^2 / 4 + 2)` which holds for ALL n ≥ 18!
      -- Equivalently `107*(n+4)^2 < 2 * 107 * (n+3)^2` <=> `(n+4)^2 < 2*(n+3)^2` <=> `n^2 + 8n + 16 < 2n^2 + 12n + 18`!
      have hsq : (n + 4) * (n + 4) < 2 * ((n + 3) * (n + 3)) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have h107 : 107 * (n + 4) * (n + 4) + 100 < 2 * (107 * (n + 3) * (n + 3)) := by
        have hL : 107 * (n + 4) * (n + 4) = 107 * ((n + 4) * (n + 4)) := Nat.mul_assoc _ _ _
        have hR : 107 * (n + 3) * (n + 3) = 107 * ((n + 3) * (n + 3)) := Nat.mul_assoc _ _ _
        rw [hL, hR]
        have hgap : (n + 4) * (n + 4) + 2 ≤ 2 * ((n + 3) * (n + 3)) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        have hm := Nat.mul_le_mul_left 107 hgap
        rw [Nat.mul_add, Nat.mul_left_comm] at hm
        omega
      have hdiv : 107 * (n + 4) * (n + 4) / 4 + 2 < 2 * (107 * (n + 3) * (n + 3) / 4 + 2) := by
        have hlt107 := h107
        clear hih hpow ih
        omega
      have h134 : n + 1 + 3 = n + 4 := by omega
      rw [h134]
      calc 107 * (n + 4) * (n + 4) / 4 + 2
          < 2 * (107 * (n + 3) * (n + 3) / 4 + 2) := hdiv
        _ < 2 * 2 ^ (n - 1) := Nat.mul_lt_mul_of_pos_left hih (by decide)

/-- Corollary: for EVERY `K ≥ 301739`, `lmnBitBound K + 1 < K / 2`! -/
theorem lmnBitBound_add_one_lt_half {K : Nat} (hK : 301739 ≤ K) :
    lmnBitBound K + 1 < K / 2 := by
  have hlog18 : 18 ≤ Nat.log2 K := by
    have hpow : 2 ^ 18 ≤ K := by
      have : (2 : Nat) ^ 18 = 262144 := by decide
      omega
    exact (Nat.le_log2 (by omega)).mpr hpow
  have hmax : max (Nat.log2 K + 3) 21 = Nat.log2 K + 3 := by omega
  unfold lmnBitBound
  dsimp only
  rw [hmax]
  have hq := lmn_quad_lt_half_pow2 (Nat.log2 K) hlog18
  have hpowK : 2 ^ Nat.log2 K ≤ K := Nat.log2_self_le (by omega)
  have hhalf : 2 ^ (Nat.log2 K - 1) ≤ K / 2 := by
    have h2 : 2 * 2 ^ (Nat.log2 K - 1) = 2 ^ Nat.log2 K := by
      have h1 : Nat.log2 K = (Nat.log2 K - 1) + 1 := by omega
      conv => rhs; rw [h1, Nat.pow_succ, Nat.mul_comm]
    omega
  omega

/-- **Theorem 18.1(c) (Complete Global Non-Existence of ALL Stern–Brocot 2-Block Cycles `u^a v^b`
Across the ENTIRE Infinite Stern–Brocot Tree — Arbitrary Unbounded $m \to \infty$, ZERO Barina Needed!):**
Under `LMN1995_GeneralBound` ALONE (zero computational verification threshold `X_0`!),
NO non-trivial positive integer Collatz cycle `IsMinCycle tMin S` (`2 ≤ tMin`) can EVER have
parity word `parityWord S tMin = rotWord r (repeatWord a u ++ repeatWord b v)` for ANY
Stern–Brocot neighbor pair `IsSternBrocotPair u v` and ANY `a, b ≥ 1`!
(Generalizes Steiner's 1977 1-cycle theorem from the root `u = [true], v = [false]` to the
entire infinite Stern–Brocot tree!) -/
theorem theorem_18_1_no_stern_brocot_two_block_cycle
    (hLMN : LMN1995_GeneralBound)
    {tMin S a b r : Nat} {u v : List Bool}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hp : IsSternBrocotPair u v) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hmatch : parityWord S tMin = rotWord r (repeatWord a u ++ repeatWord b v)) : False := by
  let w := repeatWord a u ++ repeatWord b v
  rcases theorem_16_2_cycle_denom_mod24 ht2 hcyc with ⟨_, _, hdiv_eq, _, _, _⟩
  rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨hK1, h3lt2, _⟩
  rcases theorem_12_1_unconditional_arbitrary_cycle_len_ge_94 ht2 hcyc with ⟨hK94, _⟩
  rcases parityWord_bridge S tMin with ⟨hSpw, hKpw, hBpw⟩
  let K := oddStepsCount S tMin
  have hKw : wordK w = K := by
    have h1 := congrArg wordK hmatch
    rw [wordK_rotWord, hKpw] at h1
    exact h1.symm
  have hSw : wordS w = S := by
    have h1 := congrArg wordS hmatch
    rw [wordS_rotWord, hSpw] at h1
    exact h1.symm
  -- Step 1: Cyclic-shift invariance (Theorem 17.3(a)) transfers `D ∣ wordB (parityWord S tMin)` to `D ∣ wordB w`!
  have hD_eq : wordDNat (wordK (parityWord S tMin)) (wordS (parityWord S tMin)) = 2 ^ S - 3 ^ K := by
    rw [hKpw, hSpw]; unfold wordDNat; simp [Nat.le_of_lt h3lt2, K]
  have hD_dvd_pw : wordDNat (wordK (parityWord S tMin)) (wordS (parityWord S tMin)) ∣
      wordB (parityWord S tMin) := by
    rw [hD_eq, hBpw]; exact ⟨tMin, hdiv_eq.symm⟩
  have hgcd_pw : Nat.gcd (wordDNat (wordK (parityWord S tMin)) (wordS (parityWord S tMin)))
      (wordB (parityWord S tMin)) = 2 ^ S - 3 ^ K := by
    rw [Nat.gcd_eq_left hD_dvd_pw, hD_eq]
  have hgcd_inv := theorem_17_3_gcd_rotWord_invariant r w (by rw [hKw]; exact hK1)
  rw [← hmatch, hgcd_pw] at hgcd_inv
  have hD_dvd_w : 2 ^ wordS w - 3 ^ wordK w ∣ wordB w := by
    rw [hSw, hKw, hgcd_inv]
    exact Nat.gcd_dvd_right _ _
  -- Step 2: Case split on signs of `wordD u` and `wordD v`!
  have h3lt2_w : 3 ^ wordK w < 2 ^ wordS w := by rw [hKw, hSw]; exact h3lt2
  -- First, `3^(wordK u) ≠ 2^(wordS u)` and `3^(wordK v) ≠ 2^(wordS v)` (since `wordS u ≥ 1, wordS v ≥ 1` and `wordK u ≥ 1`; wait `wordK v` could be 0 -> `3^0 = 1 < 2^1`!).
  rcases theorem_17_1_stern_brocot_determinant hp with ⟨hKu, hSu, hSv, hdet, _⟩
  have hne_u : 3 ^ wordK u ≠ 2 ^ wordS u := by
    intro heq
    have hcop := wordDNat_coprime_two (K := wordK u) hSu
    have h0 : wordDNat (wordK u) (wordS u) = 0 := by unfold wordDNat; simp [heq]
    rw [h0] at hcop
    have : Nat.gcd 0 2 = 2 := by decide
    rw [Nat.Coprime, this] at hcop
    omega
  have hv_gt : 3 ^ wordK v < 2 ^ wordS v := by
    -- If `2^(wordS v) ≤ 3^(wordK v)`, then since `S_v / K_v > S_u / K_u` (from `S_v * K_u = K_v * S_u + 1`),
    -- we would also have `2^(wordS u) < 3^(wordK u)`, hence `2^S < 3^K`, contradicting `3^K < 2^S`!
    by_cases hv : 3 ^ wordK v < 2 ^ wordS v
    · exact hv
    · exfalso
      have hv_le : 2 ^ wordS v ≤ 3 ^ wordK v := by omega
      have hKv1 : 1 ≤ wordK v := by
        by_cases h0 : wordK v = 0
        · rw [h0] at hv_le
          have h2 : 2 ≤ 2 ^ wordS v := by
            calc 2 = 2 ^ 1 := by simp
              _ ≤ 2 ^ wordS v := Nat.pow_le_pow_right (by decide) hSv
          simp at hv_le; omega
        · omega
      -- From `S_v * K_u = K_v * S_u + 1`, we have `(2^S_u)^K_v < (2^S_v)^K_u ≤ (3^K_v)^K_u = (3^K_u)^K_v`,
      -- hence `2^S_u < 3^K_u`!
      have hu_lt : 2 ^ wordS u < 3 ^ wordK u := by
        have hpow_lt : (2 ^ wordS u) ^ wordK v < (3 ^ wordK u) ^ wordK v := by
          calc (2 ^ wordS u) ^ wordK v
              = 2 ^ (wordK v * wordS u) := by rw [← Nat.pow_mul, Nat.mul_comm]
            _ < 2 ^ (wordS v * wordK u) := Nat.pow_lt_pow_right (by decide) (by omega)
            _ = (2 ^ wordS v) ^ wordK u := by rw [Nat.pow_mul]
            _ ≤ (3 ^ wordK v) ^ wordK u := Nat.pow_le_pow_left hv_le _
            _ = (3 ^ wordK u) ^ wordK v := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        by_cases hlt' : 2 ^ wordS u < 3 ^ wordK u
        · exact hlt'
        · exfalso
          exact Nat.not_lt_of_ge (Nat.pow_le_pow_left (by omega : 3 ^ wordK u ≤ 2 ^ wordS u) _) hpow_lt
      -- Then `2^(a*S_u) < 3^(a*K_u)` and `2^(b*S_v) ≤ 3^(b*K_v)` -> `2^S < 3^K`, contradiction!
      have hau : 2 ^ (a * wordS u) < 3 ^ (a * wordK u) := by
        rw [Nat.mul_comm a (wordS u), Nat.mul_comm a (wordK u), Nat.pow_mul, Nat.pow_mul]
        exact pow_mul_lt_of_lt ha hu_lt
      have hbv : 2 ^ (b * wordS v) ≤ 3 ^ (b * wordK v) := by
        rw [Nat.mul_comm b (wordS v), Nat.mul_comm b (wordK v), Nat.pow_mul, Nat.pow_mul]
        exact Nat.pow_le_pow_left hv_le b
      have hprod_lt : 2 ^ (a * wordS u + b * wordS v) < 3 ^ (a * wordK u + b * wordK v) := by
        rw [Nat.pow_add, Nat.pow_add]
        exact Nat.mul_lt_mul_of_lt_of_le hau hbv (pow_three_pos _)
      have hKw_sum : wordK w = a * wordK u + b * wordK v := by
        show wordK (repeatWord a u ++ repeatWord b v) = _
        rw [wordK_append, wordK_repeatWord, wordK_repeatWord]
      have hSw_sum : wordS w = a * wordS u + b * wordS v := by
        show wordS (repeatWord a u ++ repeatWord b v) = _
        rw [wordS_append, wordS_repeatWord, wordS_repeatWord]
      rw [hKw_sum, hSw_sum] at h3lt2_w
      omega
  -- Now if `3^(wordK u) < 2^(wordS u)`, Theorem 18.1(b) gives immediate contradiction!
  by_cases hu_pos : 3 ^ wordK u < 2 ^ wordS u
  · exact theorem_18_1_same_sign_impossible hp ha hb hu_pos hv_gt hD_dvd_w
  · -- Straddling case: `2^(wordS u) < 3^(wordK u)` AND `3^(wordK v) < 2^(wordS v)`!
    have hu_neg : 2 ^ wordS u < 3 ^ wordK u := by omega
    rcases theorem_18_1_two_block_divisibility_lock hp ha hb h3lt2_w hD_dvd_w with ⟨hdvd_u, hdvd_v⟩
    -- Compute `wordDNat (a*Ku) (a*Su) = 3^(a*Ku) - 2^(a*Su)` and `wordDNat (b*Kv) (b*Sv) = 2^(b*Sv) - 3^(b*Kv)`!
    have hau : 2 ^ (a * wordS u) < 3 ^ (a * wordK u) := by
      rw [Nat.mul_comm a (wordS u), Nat.mul_comm a (wordK u), Nat.pow_mul, Nat.pow_mul]
      exact pow_mul_lt_of_lt ha hu_neg
    have hbv : 3 ^ (b * wordK v) < 2 ^ (b * wordS v) := by
      rw [Nat.mul_comm b (wordK v), Nat.mul_comm b (wordS v), Nat.pow_mul, Nat.pow_mul]
      exact pow_mul_lt_of_lt hb hv_gt
    have hDu_val : wordDNat (a * wordK u) (a * wordS u) = 3 ^ (a * wordK u) - 2 ^ (a * wordS u) := by
      unfold wordDNat
      have hnot : ¬(3 ^ (a * wordK u) ≤ 2 ^ (a * wordS u)) := by omega
      simp [hnot]
    have hDv_val : wordDNat (b * wordK v) (b * wordS v) = 2 ^ (b * wordS v) - 3 ^ (b * wordK v) := by
      unfold wordDNat
      simp [Nat.le_of_lt hbv]
    rw [hSw, hKw, hDu_val] at hdvd_u
    rw [hSw, hKw, hDv_val] at hdvd_v
    have hD_le_u : 2 ^ S - 3 ^ K < 3 ^ (a * wordK u) := by
      have h1 := Nat.le_of_dvd (by omega : 0 < 3 ^ (a * wordK u) - 2 ^ (a * wordS u)) hdvd_u
      have hpos2 := Nat.two_pow_pos (a * wordS u)
      omega
    have hD_le_v : 2 ^ S - 3 ^ K < 2 ^ (b * wordS v) := by
      have h1 := Nat.le_of_dvd (by omega : 0 < 2 ^ (b * wordS v) - 3 ^ (b * wordK v)) hdvd_v
      have hpos3 := pow_three_pos (b * wordK v)
      omega
    -- Step 3: Derive the UNIVERSAL exponential bound `(2^S - 3^K) * 2^(K / 2) < 2^S`!
    have hK_sum : a * wordK u + b * wordK v = K := by
      rw [← hKw]
      exact (by rw [wordK_append, wordK_repeatWord, wordK_repeatWord] :
        wordK (repeatWord a u ++ repeatWord b v) = a * wordK u + b * wordK v).symm
    have hS_sum : a * wordS u + b * wordS v = S := by
      rw [← hSw]
      exact (by rw [wordS_append, wordS_repeatWord, wordS_repeatWord] :
        wordS (repeatWord a u ++ repeatWord b v) = a * wordS u + b * wordS v).symm
    have hKu_le_Su : wordK u ≤ wordS u := wordK_le_wordS u
    have hexp : (2 ^ S - 3 ^ K) * 2 ^ (K / 2) < 2 ^ S := by
      by_cases hcase : K / 2 ≤ a * wordS u
      · -- From `D < 2^(b * Sv)`: `D * 2^(K/2) ≤ D * 2^(a * Su) < 2^(b*Sv) * 2^(a*Su) = 2^S`!
        calc (2 ^ S - 3 ^ K) * 2 ^ (K / 2)
            ≤ (2 ^ S - 3 ^ K) * 2 ^ (a * wordS u) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hcase)
          _ < 2 ^ (b * wordS v) * 2 ^ (a * wordS u) :=
              Nat.mul_lt_mul_of_pos_right hD_le_v (Nat.two_pow_pos _)
          _ = 2 ^ S := by rw [← Nat.pow_add, Nat.add_comm, hS_sum]
      · -- Otherwise `a * wordK u ≤ a * wordS u < K / 2`, so `K / 2 ≤ b * wordK v`!
        have haKu_le : a * wordK u ≤ a * wordS u := Nat.mul_le_mul_left a hKu_le_Su
        have hbKv_ge : K / 2 ≤ b * wordK v := by omega
        calc (2 ^ S - 3 ^ K) * 2 ^ (K / 2)
            ≤ (2 ^ S - 3 ^ K) * 3 ^ (K / 2) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
          _ ≤ (2 ^ S - 3 ^ K) * 3 ^ (b * wordK v) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) hbKv_ge)
          _ < 3 ^ (a * wordK u) * 3 ^ (b * wordK v) :=
              Nat.mul_lt_mul_of_pos_right hD_le_u (pow_three_pos _)
          _ = 3 ^ K := by rw [← Nat.pow_add, hK_sum]
          _ < 2 ^ S := h3lt2
    -- Note: from `(2^S - 3^K) * 2^(K/2) < 2^S`, since `K/2 ≥ 47 ≥ 2`, we ALSO get:
    -- `2^S < 2 * 3^K`, and therefore `(2^S - 3^K) * 2^(K/2 - 1) < 3^K`!
    have hKhalf_ge : 47 ≤ K / 2 := by omega
    have h2S_lt_2_3K : 2 ^ S < 2 * 3 ^ K := by
      have h2_le : 2 ≤ 2 ^ (K / 2) := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ (K / 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : (2 ^ S - 3 ^ K) * 2 ≤ (2 ^ S - 3 ^ K) * 2 ^ (K / 2) :=
        Nat.mul_le_mul_left _ h2_le
      have h2 : (2 ^ S - 3 ^ K) * 2 < 2 ^ S := Nat.lt_of_le_of_lt h1 hexp
      rw [Nat.sub_mul] at h2
      have hle : 3 ^ K * 2 ≤ 2 ^ S * 2 := Nat.mul_le_mul_right 2 (Nat.le_of_lt h3lt2)
      omega
    have hexp3 : (2 ^ S - 3 ^ K) * 2 ^ (K / 2 - 1) < 3 ^ K := by
      have hmul : 2 * ((2 ^ S - 3 ^ K) * 2 ^ (K / 2 - 1)) < 2 * 3 ^ K := by
        have h1 : 2 * ((2 ^ S - 3 ^ K) * 2 ^ (K / 2 - 1)) = (2 ^ S - 3 ^ K) * 2 ^ (K / 2) := by
          have hp2 : 2 ^ (K / 2 - 1) * 2 = 2 ^ (K / 2) := by
            rw [← Nat.pow_succ]; congr 1; omega
          rw [← hp2]; ac_rfl
        rw [h1]
        exact Nat.lt_trans hexp h2S_lt_2_3K
      exact Nat.lt_of_mul_lt_mul_left hmul
    -- Step 4: Two overlapping zones!
    -- Zone 1 (`94 ≤ K ≤ 301738`): eliminated by Doc09's ALREADY-PROVED `(p13/q13, p12/q12)`!
    -- Zone 2 (`301739 ≤ K`): eliminated directly by `LMN1995_GeneralBound` + `lmnBitBound_add_one_lt_half`!
    by_cases hbig : 301739 ≤ K
    · have hlmn := hLMN K S (by omega) h3lt2
      have hlt_exp := lmnBitBound_add_one_lt_half hbig
      have hpow_le : 2 ^ lmnBitBound K ≤ 2 ^ (K / 2 - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hmul := Nat.mul_le_mul_left (2 ^ S - 3 ^ K) hpow_le
      exact Nat.not_lt_of_ge (Nat.le_trans hlmn hmul) hexp3
    · -- Zone 1: `94 ≤ K ≤ 301738`! Use `theorem_9_2_convergent_margin_exclusion` with `m = 1`, `tMin = 2^(K/2 - 1)`!
      -- Wait: `2^S * (2^(K/2) - 1) < 3^K * 2^(K/2)` => `2^S * (2^(K/2) - 1)^1 < 3^K * (2^(K/2) - 1 + 1)^1`!
      have hprod1 : 2 ^ S * (2 ^ (K / 2) - 1) ^ 1 < 3 ^ K * (2 ^ (K / 2) - 1 + 1) ^ 1 := by
        simp only [Nat.pow_one]
        have hpos := Nat.two_pow_pos (K / 2)
        have hsub : 2 ^ (K / 2) - 1 + 1 = 2 ^ (K / 2) := by omega
        rw [hsub, Nat.mul_sub, Nat.mul_one]
        rw [Nat.sub_mul] at hexp
        have hle : 3 ^ K * 2 ^ (K / 2) ≤ 2 ^ S * 2 ^ (K / 2) :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt h3lt2)
        have hle2 : 2 ^ S ≤ 2 ^ S * 2 ^ (K / 2) := by
          have h1 : 2 ^ S * 1 ≤ 2 ^ S * 2 ^ (K / 2) := Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_one] at h1; exact h1
        omega
      have hpow47 : 2 ^ 47 ≤ 2 ^ (K / 2) := Nat.pow_le_pow_right (by decide) hKhalf_ge
      have hcond : 1 * 190537 * (2 ^ 24 + K) ≤ K * (2 ^ (K / 2) - 1) := by
        have h1 : 1 * 190537 * (2 ^ 24 + K) ≤ 190537 * (16777216 + 301738) := by
          have h24 : (2 : Nat) ^ 24 = 16777216 := by decide
          rw [h24, Nat.one_mul]; exact Nat.mul_le_mul_left _ (by omega)
        have h2 : 190537 * (16777216 + 301738) ≤ 2 ^ 47 - 1 := by decide
        have h3 : 2 ^ 47 - 1 ≤ 2 ^ (K / 2) - 1 := by omega
        have h4 : 1 * (2 ^ (K / 2) - 1) ≤ K * (2 ^ (K / 2) - 1) :=
          Nat.mul_le_mul_right _ hK1
        rw [Nat.one_mul] at h4
        exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))
      have htMin1 : 1 ≤ 2 ^ (K / 2) - 1 := by
        have : 2 ≤ 2 ^ 47 := by decide
        omega
      have hdet13 : 301994 * 111202 = 176251 * 190537 + 1 := by decide
      exact theorem_9_2_convergent_margin_exclusion (pUp := 301994) (qUp := 190537)
        (pLo := 176251) (qLo := 111202) (D := 2 ^ 24) (m := 1) (tMin := 2 ^ (K / 2) - 1)
        (by decide) htMin1 (by decide) conv_lo_p12_q12 conv_margin_p13_q13 hdet13
        hK1 (by omega) h3lt2 hprod1 hcond

/-! ## Section 3: Theorem 18.2 — Stern–Brocot Renormalized $r$-Block Height & Product Bounds -/

/-- Exact predicate: starting at `x`, `collatzShort` executes parity word `w` and lands at `y`. -/
def FollowsWord (w : List Bool) (x y : Nat) : Prop :=
  parityWord (wordS w) x = w ∧ iter collatzShort (wordS w) x = y

/-- Exact trajectory equation for `FollowsWord`: `2^(wordS w) * y = 3^(wordK w) * x + wordB w`. -/
theorem followsWord_eq {w : List Bool} {x y : Nat} (h : FollowsWord w x y) :
    2 ^ wordS w * y = 3 ^ wordK w * x + wordB w := by
  rcases h with ⟨hpw, hiter⟩
  rcases trajectory_equation (wordS w) x with ⟨htraj, _⟩
  rcases parityWord_bridge (wordS w) x with ⟨_, hK, hB⟩
  rw [hpw] at hK hB
  rw [hiter, ← hK, ← hB] at htraj
  exact htraj

/-- Concatenation law for `FollowsWord`. -/
theorem followsWord_append {u v : List Bool} {x y z : Nat}
    (hu : FollowsWord u x y) (hv : FollowsWord v y z) :
    FollowsWord (u ++ v) x z := by
  rcases hu with ⟨hpwu, hiteru⟩
  rcases hv with ⟨hpwv, hiterv⟩
  -- Helper: `parityWord (m + n) x = parityWord m x ++ parityWord n (iter collatzShort m x)`!
  have hpw_add : ∀ m n a, parityWord (m + n) a = parityWord m a ++ parityWord n (iter collatzShort m a) := by
    intro m
    induction m with
    | zero => intro n a; simp [parityWord, iter]
    | succ m ih =>
      intro n a
      have h1 : (m + 1) + n = (m + n) + 1 := by omega
      rw [h1]
      show decide (a % 2 = 1) :: parityWord (m + n) (collatzShort a) =
        (decide (a % 2 = 1) :: parityWord m (collatzShort a)) ++
        parityWord n (iter collatzShort (m + 1) a)
      rw [List.cons_append, ih n (collatzShort a), iter_succ]
  constructor
  · rw [wordS_append, hpw_add, hpwu, hiteru, hpwv]
  · rw [wordS_append, iter_add, hiteru, hiterv]

/-- One renormalized `(u, v)`-block transition `(a, b)` (`a, b ≥ 1`): applies `u^a` then `v^b`. -/
def IsSBBlockStep (u v : List Bool) (a b x yNext : Nat) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ ∃ z, FollowsWord (repeatWord a u) x z ∧ FollowsWord (repeatWord b v) z yNext

/-- An `r`-block `{u, v}`-chain over blocks `[(a_0, b_0), ..., (a_{r-1}, b_{r-1})]`. -/
def IsSBBlockChain (u v : List Bool) : List (Nat × Nat) → Nat → Nat → Prop
  | [], x, y => x = y
  | (a, b) :: rest, x, y =>
    ∃ xNext, IsSBBlockStep u v a b x xNext ∧ IsSBBlockChain u v rest xNext y

def sumA : List (Nat × Nat) → Nat
  | [] => 0
  | (a, _) :: rest => a + sumA rest

def sumB : List (Nat × Nat) → Nat
  | [] => 0
  | (_, b) :: rest => b + sumB rest

/-- Full concatenated parity word of a block list `blocks` over `(u, v)`. -/
def blocksWord (u v : List Bool) : List (Nat × Nat) → List Bool
  | [] => []
  | (a, b) :: rest => repeatWord a u ++ repeatWord b v ++ blocksWord u v rest

theorem blocksWord_counts (u v : List Bool) (blocks : List (Nat × Nat)) :
    wordK (blocksWord u v blocks) = sumA blocks * wordK u + sumB blocks * wordK v ∧
    wordS (blocksWord u v blocks) = sumA blocks * wordS u + sumB blocks * wordS v := by
  induction blocks with
  | nil => simp [blocksWord, sumA, sumB, wordK, wordS]
  | cons hd rest ih =>
    rcases hd with ⟨a, b⟩
    rcases ih with ⟨hK, hS⟩
    simp only [blocksWord, sumA, sumB]
    rw [wordK_append, wordK_append, wordK_repeatWord, wordK_repeatWord, hK]
    rw [wordS_append, wordS_append, wordS_repeatWord, wordS_repeatWord, hS]
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    constructor <;> omega

theorem isSBBlockChain_followsWord {u v : List Bool} {blocks : List (Nat × Nat)} {x y : Nat}
    (hc : IsSBBlockChain u v blocks x y) :
    FollowsWord (blocksWord u v blocks) x y := by
  induction blocks generalizing x with
  | nil =>
    simp only [IsSBBlockChain] at hc
    subst hc
    exact ⟨rfl, rfl⟩
  | cons hd rest ih =>
    rcases hd with ⟨a, b⟩
    rcases hc with ⟨xNext, ⟨_, _, z, hu, hv⟩, hrest⟩
    exact followsWord_append (followsWord_append hu hv) (ih hrest)

/-- **Theorem 18.2(a) (Exact Renormalized Single-Block Laws — $2$-Adic Lock, Height Step & Product Step):**
For ANY straddling Stern–Brocot pair `(u, v)` (`2^(S_u) < 3^(K_u)` and `3^(K_v) < 2^(S_v)`),
setting `D1 = 3^K_u - 2^S_u`, `D2 = 2^S_v - 3^K_v`, `B1 = wordB u`, `B2 = wordB v`, `Δ = B1*D2 + B2*D1`,
and `W(t) = D1 * t + B1`:
For EVERY block step `IsSBBlockStep u v a b x yNext` with `B2 < D2 * yNext`:
1. **Exact $2$-Adic Valuation Lock:** `2^(a * S_u) ∣ W(x)` and `2^(a * S_u) ≤ W(x)`,
2. **Exact Height Step:** If `3^(p * K_u) ≤ 2^(q * S_u)` (`1 ≤ p ≤ q`), then `(W(yNext))^p < (W(x))^q`,
3. **Exact Product Step:** `2^(a * S_u + b * S_v) * (D2 * W(yNext) - Δ) < 3^(a * K_u + b * K_v) * (D2 * W(x))`! -/
theorem theorem_18_2_renormalized_block_step {u v : List Bool}
    (hp : IsSternBrocotPair u v)
    (hu_neg : 2 ^ wordS u < 3 ^ wordK u)
    (hv_pos : 3 ^ wordK v < 2 ^ wordS v)
    {a b x yNext : Nat} (hstep : IsSBBlockStep u v a b x yNext)
    (habove : wordB v < (2 ^ wordS v - 3 ^ wordK v) * yNext) :
    let D1 := 3 ^ wordK u - 2 ^ wordS u
    let D2 := 2 ^ wordS v - 3 ^ wordK v
    let Δ := wordB u * D2 + wordB v * D1
    let Wx := D1 * x + wordB u
    let Wy := D1 * yNext + wordB u
    2 ^ (a * wordS u) ∣ Wx ∧
    2 ^ (a * wordS u) ≤ Wx ∧
    2 ^ (a * wordS u) * Wy < 3 ^ (a * wordK u) * Wx ∧
    Δ < D2 * Wy ∧
    2 ^ (a * wordS u + b * wordS v) * (D2 * Wy - Δ) < 3 ^ (a * wordK u + b * wordK v) * (D2 * Wx) := by
  intro D1 D2 Δ Wx Wy
  rcases theorem_17_1_stern_brocot_determinant hp with ⟨hKu, hSu, hSv, _, _⟩
  rcases hstep with ⟨ha, hb, z, hfu, hfv⟩
  have heq_u := followsWord_eq hfu
  have heq_v := followsWord_eq hfv
  rw [wordS_repeatWord, wordK_repeatWord] at heq_u heq_v
  -- Step 1: Derive `2^(a * S_u) * (D1 * z + B1) = 3^(a * K_u) * (D1 * x + B1)`!
  have hau : 2 ^ (a * wordS u) < 3 ^ (a * wordK u) := by
    rw [Nat.mul_comm a (wordS u), Nat.mul_comm a (wordK u), Nat.pow_mul, Nat.pow_mul]
    exact pow_mul_lt_of_lt ha hu_neg
  have hbv : 3 ^ (b * wordK v) < 2 ^ (b * wordS v) := by
    rw [Nat.mul_comm b (wordK v), Nat.mul_comm b (wordS v), Nat.pow_mul, Nat.pow_mul]
    exact pow_mul_lt_of_lt hb hv_pos
  have hBua : D1 * wordB (repeatWord a u) = wordB u * (3 ^ (a * wordK u) - 2 ^ (a * wordS u)) := by
    have hid := wordB_repeatWord_identity a u
    have hDu : wordD u = -((D1 : Nat) : Int) := by
      unfold wordD
      have hp2 : ((2 ^ wordS u : Nat) : Int) = (2 : Int) ^ wordS u := by simp
      have hp3 : ((3 ^ wordK u : Nat) : Int) = (3 : Int) ^ wordK u := by simp
      rw [← hp2, ← hp3, Int.ofNat_sub (Nat.le_of_lt hu_neg)]; omega
    have hDua : wordD (repeatWord a u) = -(((3 ^ (a * wordK u) - 2 ^ (a * wordS u) : Nat) : Int)) := by
      unfold wordD
      rw [wordS_repeatWord, wordK_repeatWord]
      have hp2 : ((2 ^ (a * wordS u) : Nat) : Int) = (2 : Int) ^ (a * wordS u) := by simp
      have hp3 : ((3 ^ (a * wordK u) : Nat) : Int) = (3 : Int) ^ (a * wordK u) := by simp
      rw [← hp2, ← hp3, Int.ofNat_sub (Nat.le_of_lt hau)]; omega
    rw [hDu, hDua] at hid
    have hneg : -(((D1 * wordB (repeatWord a u) : Nat) : Int)) =
        -(((wordB u * (3 ^ (a * wordK u) - 2 ^ (a * wordS u)) : Nat) : Int)) := by
      push_cast
      rw [Int.neg_mul, Int.mul_neg] at hid
      exact hid
    exact Int.ofNat.inj (Int.neg_inj.mp hneg)
  have hBvb : D2 * wordB (repeatWord b v) = wordB v * (2 ^ (b * wordS v) - 3 ^ (b * wordK v)) := by
    have hid := wordB_repeatWord_identity b v
    have hDv : wordD v = ((D2 : Nat) : Int) := by
      unfold wordD
      have hp2 : ((2 ^ wordS v : Nat) : Int) = (2 : Int) ^ wordS v := by simp
      have hp3 : ((3 ^ wordK v : Nat) : Int) = (3 : Int) ^ wordK v := by simp
      rw [← hp2, ← hp3]
      exact (Int.ofNat_sub (Nat.le_of_lt hv_pos)).symm
    have hDvb : wordD (repeatWord b v) = ((2 ^ (b * wordS v) - 3 ^ (b * wordK v) : Nat) : Int) := by
      unfold wordD
      rw [wordS_repeatWord, wordK_repeatWord]
      have hp2 : ((2 ^ (b * wordS v) : Nat) : Int) = (2 : Int) ^ (b * wordS v) := by simp
      have hp3 : ((3 ^ (b * wordK v) : Nat) : Int) = (3 : Int) ^ (b * wordK v) := by simp
      rw [← hp2, ← hp3]
      exact (Int.ofNat_sub (Nat.le_of_lt hbv)).symm
    rw [hDv, hDvb] at hid
    exact Int.ofNat.inj (by push_cast; exact hid)
  let Wz := D1 * z + wordB u
  have hEq1 : 2 ^ (a * wordS u) * Wz = 3 ^ (a * wordK u) * Wx := by
    have hmul : D1 * (2 ^ (a * wordS u) * z) = D1 * (3 ^ (a * wordK u) * x + wordB (repeatWord a u)) :=
      congrArg (D1 * ·) heq_u
    rw [Nat.mul_add, hBua, Nat.mul_sub] at hmul
    have hle : wordB u * 2 ^ (a * wordS u) ≤ wordB u * 3 ^ (a * wordK u) :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hau)
    have hL : 2 ^ (a * wordS u) * Wz = D1 * (2 ^ (a * wordS u) * z) + wordB u * 2 ^ (a * wordS u) := by
      show 2 ^ (a * wordS u) * (D1 * z + wordB u) = _
      rw [Nat.mul_add]; ac_rfl
    have hR : 3 ^ (a * wordK u) * Wx = D1 * (3 ^ (a * wordK u) * x) + wordB u * 3 ^ (a * wordK u) := by
      show 3 ^ (a * wordK u) * (D1 * x + wordB u) = _
      rw [Nat.mul_add]; ac_rfl
    omega
  -- Step 2: Exact 2-adic divisibility `2^(a * S_u) ∣ Wx` and `2^(a * S_u) ≤ Wx`!
  have hdvd_Wx : 2 ^ (a * wordS u) ∣ Wx := by
    have hcop : Nat.Coprime (2 ^ (a * wordS u)) (3 ^ (a * wordK u)) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    exact hcop.dvd_of_dvd_mul_left ⟨Wz, hEq1.symm⟩
  have hB1_pos : 1 ≤ wordB u := by
    have h1 := (theorem_17_2_corner_bounds u).1
    have h3 : 3 ^ wordK u - 2 ^ wordK u ≥ 1 := by
      have : 2 ^ wordK u < 3 ^ wordK u := pow_mul_lt_of_lt hKu (by decide)
      omega
    omega
  have hWx_pos : 0 < Wx := by show 0 < D1 * x + wordB u; omega
  have h2le_Wx : 2 ^ (a * wordS u) ≤ Wx := Nat.le_of_dvd hWx_pos hdvd_Wx
  -- Step 3: Derive `2^(b * S_v) * (D2 * Wy - Δ) = 3^(b * K_v) * (D2 * Wz - Δ)`!
  have hWy_sub : D2 * Wy - Δ = D1 * (D2 * yNext - wordB v) := by
    have h1 : D2 * Wy = D1 * (D2 * yNext) + wordB u * D2 := by
      show D2 * (D1 * yNext + wordB u) = _; rw [Nat.mul_add]; ac_rfl
    have h2 : D1 * (D2 * yNext - wordB v) = D1 * (D2 * yNext) - wordB v * D1 := by
      rw [Nat.mul_sub, Nat.mul_comm D1 (wordB v)]
    have h3 : wordB v * D1 ≤ D1 * (D2 * yNext) := by
      rw [Nat.mul_comm (wordB v) D1]; exact Nat.mul_le_mul_left D1 (Nat.le_of_lt habove)
    show D2 * Wy - (wordB u * D2 + wordB v * D1) = D1 * (D2 * yNext - wordB v)
    omega
  have hD1_pos : 1 ≤ D1 := by omega
  have hDelta_lt_Wy : Δ < D2 * Wy := by
    have hsub_pos : 0 < D2 * yNext - wordB v := Nat.sub_pos_of_lt habove
    have h1 : 0 < D1 * (D2 * yNext - wordB v) := Nat.mul_pos hD1_pos hsub_pos
    omega
  have hEq2_y : 2 ^ (b * wordS v) * (D2 * yNext - wordB v) + wordB v * 3 ^ (b * wordK v) =
      3 ^ (b * wordK v) * (D2 * z) := by
    have hmul : D2 * (2 ^ (b * wordS v) * yNext) = D2 * (3 ^ (b * wordK v) * z + wordB (repeatWord b v)) :=
      congrArg (D2 * ·) heq_v
    rw [Nat.mul_add, hBvb, Nat.mul_sub] at hmul
    have hle : wordB v * 3 ^ (b * wordK v) ≤ wordB v * 2 ^ (b * wordS v) :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hbv)
    have hL : 2 ^ (b * wordS v) * (D2 * yNext - wordB v) =
        D2 * (2 ^ (b * wordS v) * yNext) - wordB v * 2 ^ (b * wordS v) := by
      rw [Nat.mul_sub]; ac_rfl
    have hR : 3 ^ (b * wordK v) * (D2 * z) = D2 * (3 ^ (b * wordK v) * z) := by ac_rfl
    have hle_y : wordB v * 2 ^ (b * wordS v) ≤ D2 * (2 ^ (b * wordS v) * yNext) := by
      have : D2 * (2 ^ (b * wordS v) * yNext) = (D2 * yNext) * 2 ^ (b * wordS v) := by ac_rfl
      rw [this]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt habove)
    omega
  have hz_above : wordB v < D2 * z := by
    have hsub_pos : 0 < D2 * yNext - wordB v := Nat.sub_pos_of_lt habove
    have hpos_lhs : 0 < 2 ^ (b * wordS v) * (D2 * yNext - wordB v) :=
      Nat.mul_pos (Nat.two_pow_pos _) hsub_pos
    have hlt_mul : 3 ^ (b * wordK v) * wordB v < 3 ^ (b * wordK v) * (D2 * z) := by
      have : 3 ^ (b * wordK v) * wordB v = wordB v * 3 ^ (b * wordK v) := Nat.mul_comm _ _
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hWz_sub : D2 * Wz - Δ = D1 * (D2 * z - wordB v) := by
    have h1 : D2 * Wz = D1 * (D2 * z) + wordB u * D2 := by
      show D2 * (D1 * z + wordB u) = _; rw [Nat.mul_add]; ac_rfl
    have h2 : D1 * (D2 * z - wordB v) = D1 * (D2 * z) - wordB v * D1 := by
      rw [Nat.mul_sub, Nat.mul_comm D1 (wordB v)]
    have h3 : wordB v * D1 ≤ D1 * (D2 * z) := by
      rw [Nat.mul_comm (wordB v) D1]; exact Nat.mul_le_mul_left D1 (Nat.le_of_lt hz_above)
    show D2 * Wz - (wordB u * D2 + wordB v * D1) = D1 * (D2 * z - wordB v)
    omega
  have hEq2 : 2 ^ (b * wordS v) * (D2 * Wy - Δ) = 3 ^ (b * wordK v) * (D2 * Wz - Δ) := by
    rw [hWy_sub, hWz_sub]
    have h1 : 2 ^ (b * wordS v) * (D2 * yNext - wordB v) = 3 ^ (b * wordK v) * (D2 * z - wordB v) := by
      rw [Nat.mul_sub (3 ^ (b * wordK v))]
      have hle : 3 ^ (b * wordK v) * wordB v ≤ 3 ^ (b * wordK v) * (D2 * z) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hz_above)
      have hcomm : 3 ^ (b * wordK v) * wordB v = wordB v * 3 ^ (b * wordK v) := Nat.mul_comm _ _
      rw [hcomm] at hle ⊢
      omega
    calc 2 ^ (b * wordS v) * (D1 * (D2 * yNext - wordB v))
        = D1 * (2 ^ (b * wordS v) * (D2 * yNext - wordB v)) := by ac_rfl
      _ = D1 * (3 ^ (b * wordK v) * (D2 * z - wordB v)) := by rw [h1]
      _ = 3 ^ (b * wordK v) * (D1 * (D2 * z - wordB v)) := by ac_rfl
  -- Step 4: Height inequality `Wy < Wz`, hence `2^(a * S_u) * Wy < 3^(a * K_u) * Wx`!
  have hWy_lt_Wz : Wy < Wz := by
    have hsub_lt : D2 * Wy - Δ < D2 * Wz - Δ := by
      have hmul_lt : 3 ^ (b * wordK v) * (D2 * Wy - Δ) < 3 ^ (b * wordK v) * (D2 * Wz - Δ) := by
        rw [← hEq2]
        exact Nat.mul_lt_mul_of_pos_right hbv (by omega)
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    have hmul_D2 : D2 * Wy < D2 * Wz := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul_D2
  have hHeightStep : 2 ^ (a * wordS u) * Wy < 3 ^ (a * wordK u) * Wx := by
    rw [← hEq1]
    exact Nat.mul_lt_mul_of_pos_left hWy_lt_Wz (Nat.two_pow_pos _)
  -- Step 5: Product inequality `2^(a*Su + b*Sv) * (D2*Wy - Δ) < 3^(a*Ku + b*Kv) * (D2*Wx)`!
  have hDelta_pos : 0 < Δ := by
    have hD2_pos : 1 ≤ D2 := by omega
    have : 1 ≤ wordB u * D2 := Nat.mul_pos hB1_pos hD2_pos
    show 0 < wordB u * D2 + wordB v * D1; omega
  have hWz_sub_lt : D2 * Wz - Δ < D2 * Wz := by
    have hpos : 0 < D1 * (D2 * z - wordB v) := Nat.mul_pos hD1_pos (by omega)
    omega
  have hProdStep : 2 ^ (a * wordS u + b * wordS v) * (D2 * Wy - Δ) <
      3 ^ (a * wordK u + b * wordK v) * (D2 * Wx) := by
    calc 2 ^ (a * wordS u + b * wordS v) * (D2 * Wy - Δ)
        = 2 ^ (a * wordS u) * (2 ^ (b * wordS v) * (D2 * Wy - Δ)) := by rw [Nat.pow_add, Nat.mul_assoc]
      _ = 2 ^ (a * wordS u) * (3 ^ (b * wordK v) * (D2 * Wz - Δ)) := by rw [hEq2]
      _ < 2 ^ (a * wordS u) * (3 ^ (b * wordK v) * (D2 * Wz)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hWz_sub_lt (pow_three_pos _)) (Nat.two_pow_pos _)
      _ = 3 ^ (b * wordK v) * (D2 * (2 ^ (a * wordS u) * Wz)) := by ac_rfl
      _ = 3 ^ (b * wordK v) * (D2 * (3 ^ (a * wordK u) * Wx)) := by rw [hEq1]
      _ = 3 ^ (a * wordK u + b * wordK v) * (D2 * Wx) := by rw [Nat.pow_add]; ac_rfl
  exact ⟨hdvd_Wx, h2le_Wx, hHeightStep, hDelta_lt_Wy, hProdStep⟩

/-- **Theorem 18.2(b) (Stern–Brocot Renormalized Exponential Height Bound — Generalizing Theorem 9.1):**
For ANY straddling Stern–Brocot pair `(u, v)`, ANY rational upper bound `3^(p * K_u) ≤ 2^(q * S_u)`
(`1 ≤ p ≤ q`), and ANY `r`-block `{u, v}`-chain `IsSBBlockChain u v blocks y0 yEnd` staying above
`x_v` (`∀ y_i, wordB v < D2 * y_i`):
**`2^(p^(r - 1) * (sumA blocks * S_u)) ≤ (D1 * y0 + wordB u)^(heightExp p q r)`**! -/
theorem theorem_18_2_renormalized_height_bound {u v : List Bool}
    (hp : IsSternBrocotPair u v)
    (hu_neg : 2 ^ wordS u < 3 ^ wordK u)
    (hv_pos : 3 ^ wordK v < 2 ^ wordS v)
    {p q : Nat} (hp1 : 1 ≤ p) (hpq : p ≤ q)
    (h32 : 3 ^ (p * wordK u) ≤ 2 ^ (q * wordS u))
    (blocks : List (Nat × Nat)) (y0 yEnd : Nat)
    (hchain : IsSBBlockChain u v blocks y0 yEnd)
    (habove_all : ∀ k, k ≤ blocks.length →
      ∀ y, IsSBBlockChain u v (blocks.take k) y0 y → wordB v < (2 ^ wordS v - 3 ^ wordK v) * y) :
    let D1 := 3 ^ wordK u - 2 ^ wordS u
    let r := blocks.length
    2 ^ (p ^ (r - 1) * (sumA blocks * wordS u)) ≤ (D1 * y0 + wordB u) ^ heightExp p q r := by
  intro D1
  induction blocks generalizing y0 with
  | nil => simp [sumA, heightExp]
  | cons hd rest ih =>
    rcases hd with ⟨a, b⟩
    rcases hchain with ⟨yNext, hstep, hrest⟩
    have hyNext_above : wordB v < (2 ^ wordS v - 3 ^ wordK v) * yNext := by
      have h1 : IsSBBlockChain u v ([(a, b)]) y0 yNext := ⟨yNext, hstep, rfl⟩
      exact habove_all 1 (by simp) yNext h1
    rcases theorem_18_2_renormalized_block_step hp hu_neg hv_pos hstep hyNext_above with
      ⟨_, h2a_le, hHstep, _, _⟩
    let W0 := D1 * y0 + wordB u
    let W1 := D1 * yNext + wordB u
    -- Step 1: Single-step amplification `W1^p < W0^q`!
    have hamp : W1 ^ p < W0 ^ q := by
      have hpow_lt : (2 ^ (a * wordS u) * W1) ^ p < (3 ^ (a * wordK u) * W0) ^ p :=
        pow_mul_lt_of_lt hp1 hHstep
      rw [Nat.mul_pow, Nat.mul_pow] at hpow_lt
      have h3le : (3 ^ (a * wordK u)) ^ p ≤ (2 ^ (q * wordS u)) ^ a := by
        rw [← Nat.pow_mul, show a * wordK u * p = (p * wordK u) * a by ac_rfl, Nat.pow_mul]
        exact Nat.pow_le_pow_left h32 a
      have hsplit : (2 ^ (q * wordS u)) ^ a = (2 ^ (a * wordS u)) ^ p * (2 ^ (a * wordS u)) ^ (q - p) := by
        rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
        congr 1
        calc q * wordS u * a = (p + (q - p)) * (a * wordS u) := by
              have : p + (q - p) = q := by omega
              rw [this]; ac_rfl
          _ = p * (a * wordS u) + (q - p) * (a * wordS u) := Nat.add_mul _ _ _
          _ = a * wordS u * p + a * wordS u * (q - p) := by rw [Nat.mul_comm p, Nat.mul_comm (q - p)]
      have hlt2 : (2 ^ (a * wordS u)) ^ p * W1 ^ p <
          (2 ^ (a * wordS u)) ^ p * ((2 ^ (a * wordS u)) ^ (q - p) * W0 ^ p) := by
        calc (2 ^ (a * wordS u)) ^ p * W1 ^ p
            < (3 ^ (a * wordK u)) ^ p * W0 ^ p := hpow_lt
          _ ≤ (2 ^ (q * wordS u)) ^ a * W0 ^ p := Nat.mul_le_mul_right _ h3le
          _ = (2 ^ (a * wordS u)) ^ p * ((2 ^ (a * wordS u)) ^ (q - p) * W0 ^ p) := by
              rw [hsplit, Nat.mul_assoc]
      have hlt3 : W1 ^ p < (2 ^ (a * wordS u)) ^ (q - p) * W0 ^ p := Nat.lt_of_mul_lt_mul_left hlt2
      have hpow_le : (2 ^ (a * wordS u)) ^ (q - p) ≤ W0 ^ (q - p) := Nat.pow_le_pow_left h2a_le (q - p)
      calc W1 ^ p
          < (2 ^ (a * wordS u)) ^ (q - p) * W0 ^ p := hlt3
        _ ≤ W0 ^ (q - p) * W0 ^ p := Nat.mul_le_mul_right _ hpow_le
        _ = W0 ^ q := by rw [← Nat.pow_add]; congr 1; omega
    -- Step 2: Combine with IH on `rest`!
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, Nat.pow_zero,
        Nat.one_mul, sumA, Nat.add_zero, heightExp, Nat.mul_zero, Nat.zero_add, Nat.pow_one]
      exact h2a_le
    | cons hd2 rest2 =>
      have habove_rest : ∀ k, k ≤ (hd2 :: rest2).length →
          ∀ y, IsSBBlockChain u v ((hd2 :: rest2).take k) yNext y →
            wordB v < (2 ^ wordS v - 3 ^ wordK v) * y := by
        intro k hk y htake
        have hfull : IsSBBlockChain u v (((a, b) :: hd2 :: rest2).take (k + 1)) y0 y :=
          ⟨yNext, hstep, htake⟩
        exact habove_all (k + 1) (by simp at hk ⊢; omega) y hfull
      have hih := ih yNext hrest habove_rest
      let m := (hd2 :: rest2).length
      have hm1 : 1 ≤ m := by simp [m]
      -- Raise `hih` (`2^(p^(m-1) * (sumA rest * Su)) ≤ W1^(heightExp p q m)`) to the `p`-th power!
      have hih_p : 2 ^ (p ^ m * (sumA (hd2 :: rest2) * wordS u)) ≤ W0 ^ (q * heightExp p q m) := by
        have h1 := Nat.pow_le_pow_left hih p
        rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
        have hexpL : p ^ (m - 1) * (sumA (hd2 :: rest2) * wordS u) * p =
            p ^ m * (sumA (hd2 :: rest2) * wordS u) := by
          have hp_eq : p ^ (m - 1) * p = p ^ m := by
            rw [← Nat.pow_succ]; congr 1
          rw [← hp_eq]; ac_rfl
        rw [hexpL] at h1
        calc 2 ^ (p ^ m * (sumA (hd2 :: rest2) * wordS u))
            ≤ W1 ^ (heightExp p q m * p) := h1
          _ = (W1 ^ p) ^ heightExp p q m := by rw [Nat.mul_comm, Nat.pow_mul]
          _ ≤ (W0 ^ q) ^ heightExp p q m := Nat.pow_le_pow_left (Nat.le_of_lt hamp) _
          _ = W0 ^ (q * heightExp p q m) := by rw [← Nat.pow_mul]
      -- Raise `h2a_le` (`2^(a * Su) ≤ W0`) to the `p^m`-th power!
      have ha_pm : 2 ^ (p ^ m * (a * wordS u)) ≤ W0 ^ (p ^ m) := by
        have h1 := Nat.pow_le_pow_left h2a_le (p ^ m)
        rw [← Nat.pow_mul, Nat.mul_comm (a * wordS u)] at h1
        exact h1
      -- Multiply `ha_pm` and `hih_p`!
      have hlen_eq : ((a, b) :: hd2 :: rest2).length - 1 = m := by simp [m]
      have hhe_eq : heightExp p q ((a, b) :: hd2 :: rest2).length = q * heightExp p q m + p ^ m := by
        show heightExp p q (m + 1) = _; rfl
      dsimp only
      rw [hlen_eq, hhe_eq, sumA, Nat.add_mul, Nat.mul_add, Nat.pow_add, Nat.pow_add]
      have hprod := Nat.mul_le_mul ha_pm hih_p
      rw [Nat.mul_comm (W0 ^ p ^ m)] at hprod
      exact hprod

/-- **Theorem 18.2(c) (Stern–Brocot Renormalized $r$-Block Product Bound — Generalizing Theorem 9.2(a)):**
For ANY straddling Stern–Brocot pair `(u, v)` and ANY `r`-block `{u, v}`-cycle
`IsSBBlockChain u v blocks y0 y0` (`1 ≤ blocks.length`) with minimum block-start `yMin`
(`wordB v < D2 * yMin` and every block-start `y_i ≥ yMin`), letting
`K = sumA blocks * wordK u + sumB blocks * wordK v`,
`S = sumA blocks * wordS u + sumB blocks * wordS v`,
`WMin = D1 * yMin + wordB u`, `Δ = wordB u * D2 + wordB v * D1`:
**`2^S * (D2 * WMin - Δ)^r < 3^K * (D2 * WMin)^r`**! -/
theorem theorem_18_2_renormalized_product_bound {u v : List Bool}
    (hp : IsSternBrocotPair u v)
    (hu_neg : 2 ^ wordS u < 3 ^ wordK u)
    (hv_pos : 3 ^ wordK v < 2 ^ wordS v)
    (blocks : List (Nat × Nat)) (y0 yMin : Nat)
    (hne : 1 ≤ blocks.length)
    (hcyc : IsSBBlockChain u v blocks y0 y0)
    (hmin_above : wordB v < (2 ^ wordS v - 3 ^ wordK v) * yMin)
    (hmin_all : ∀ k, k ≤ blocks.length →
      ∀ y, IsSBBlockChain u v (blocks.take k) y0 y → yMin ≤ y) :
    let D1 := 3 ^ wordK u - 2 ^ wordS u
    let D2 := 2 ^ wordS v - 3 ^ wordK v
    let Δ := wordB u * D2 + wordB v * D1
    let WMin := D1 * yMin + wordB u
    let K := sumA blocks * wordK u + sumB blocks * wordK v
    let S := sumA blocks * wordS u + sumB blocks * wordS v
    2 ^ S * (D2 * WMin - Δ) ^ blocks.length < 3 ^ K * (D2 * WMin) ^ blocks.length := by
  intro D1 D2 Δ WMin
  -- First prove the open-chain version by induction on `blocks`!
  have hD1_pos : 1 ≤ D1 := by omega
  have hD2_pos : 1 ≤ D2 := by omega
  have hDelta_lt_WMin : Δ < D2 * WMin := by
    have h1 : D2 * WMin - Δ = D1 * (D2 * yMin - wordB v) := by
      have ha : D2 * WMin = D1 * (D2 * yMin) + wordB u * D2 := by
        show D2 * (D1 * yMin + wordB u) = _; rw [Nat.mul_add]; ac_rfl
      have hb : D1 * (D2 * yMin - wordB v) = D1 * (D2 * yMin) - wordB v * D1 := by
        rw [Nat.mul_sub, Nat.mul_comm D1 (wordB v)]
      have hc : wordB v * D1 ≤ D1 * (D2 * yMin) := by
        rw [Nat.mul_comm (wordB v) D1]; exact Nat.mul_le_mul_left D1 (Nat.le_of_lt hmin_above)
      show D2 * WMin - (wordB u * D2 + wordB v * D1) = D1 * (D2 * yMin - wordB v)
      omega
    have hsub_pos : 0 < D2 * yMin - wordB v := Nat.sub_pos_of_lt hmin_above
    have hpos : 0 < D1 * (D2 * yMin - wordB v) := Nat.mul_pos hD1_pos hsub_pos
    omega
  have hchain_prod : ∀ (bs : List (Nat × Nat)) (x0 xEnd : Nat),
      1 ≤ bs.length →
      IsSBBlockChain u v bs x0 xEnd →
      (∀ k, k ≤ bs.length → ∀ y, IsSBBlockChain u v (bs.take k) x0 y → yMin ≤ y) →
      2 ^ (sumA bs * wordS u + sumB bs * wordS v) * (D2 * WMin - Δ) ^ bs.length * (D2 * (D1 * xEnd + wordB u)) <
      3 ^ (sumA bs * wordK u + sumB bs * wordK v) * (D2 * WMin) ^ bs.length * (D2 * (D1 * x0 + wordB u)) := by
    intro bs
    induction bs with
    | nil => intro _ _ h; simp at h
    | cons hd rest ih =>
      intro x0 xEnd _ hch hmin_bs
      rcases hd with ⟨a, b⟩
      rcases hch with ⟨x1, hstep, hrest⟩
      have hx1_ge : yMin ≤ x1 := hmin_bs 1 (by simp) x1 ⟨x1, hstep, rfl⟩
      have hx1_above : wordB v < D2 * x1 :=
        Nat.lt_of_lt_of_le hmin_above (Nat.mul_le_mul_left D2 hx1_ge)
      rcases theorem_18_2_renormalized_block_step hp hu_neg hv_pos hstep hx1_above with
        ⟨_, _, _, hDelta_lt_W1, hPstep⟩
      -- Cross-multiplication inequality: `(D2*WMin - Δ) * (D2*W1) ≤ (D2*W1 - Δ) * (D2*WMin)`!
      let W0 := D1 * x0 + wordB u
      let W1 := D1 * x1 + wordB u
      have hWMin_le_W1 : D2 * WMin ≤ D2 * W1 := by
        apply Nat.mul_le_mul_left D2
        show D1 * yMin + wordB u ≤ D1 * x1 + wordB u
        exact Nat.add_le_add_right (Nat.mul_le_mul_left D1 hx1_ge) _
      have hcross : (D2 * WMin - Δ) * (D2 * W1) ≤ (D2 * W1 - Δ) * (D2 * WMin) := by
        rw [Nat.sub_mul (D2 * WMin) Δ, Nat.sub_mul (D2 * W1) Δ]
        have hcomm : D2 * WMin * (D2 * W1) = D2 * W1 * (D2 * WMin) := Nat.mul_comm _ _
        have hle_Δ : Δ * (D2 * WMin) ≤ Δ * (D2 * W1) := Nat.mul_le_mul_left Δ hWMin_le_W1
        have hle1 : Δ * (D2 * W1) ≤ D2 * WMin * (D2 * W1) := Nat.mul_le_mul_right _ (Nat.le_of_lt hDelta_lt_WMin)
        have hle2 : Δ * (D2 * WMin) ≤ D2 * W1 * (D2 * WMin) := Nat.mul_le_mul_right _ (Nat.le_of_lt hDelta_lt_W1)
        rw [hcomm] at hle1 ⊢
        omega
      have hstep_scaled : 2 ^ (a * wordS u + b * wordS v) * (D2 * WMin - Δ) * (D2 * W1) <
          3 ^ (a * wordK u + b * wordK v) * (D2 * WMin) * (D2 * W0) := by
        calc 2 ^ (a * wordS u + b * wordS v) * (D2 * WMin - Δ) * (D2 * W1)
            = 2 ^ (a * wordS u + b * wordS v) * ((D2 * WMin - Δ) * (D2 * W1)) := Nat.mul_assoc _ _ _
          _ ≤ 2 ^ (a * wordS u + b * wordS v) * ((D2 * W1 - Δ) * (D2 * WMin)) :=
              Nat.mul_le_mul_left _ hcross
          _ = (2 ^ (a * wordS u + b * wordS v) * (D2 * W1 - Δ)) * (D2 * WMin) := by ac_rfl
          _ < (3 ^ (a * wordK u + b * wordK v) * (D2 * W0)) * (D2 * WMin) :=
              Nat.mul_lt_mul_of_pos_right hPstep (by omega)
          _ = 3 ^ (a * wordK u + b * wordK v) * (D2 * WMin) * (D2 * W0) := by ac_rfl
      cases rest with
      | nil =>
        simp only [IsSBBlockChain] at hrest
        subst hrest
        simpa [sumA, sumB, Nat.pow_one] using hstep_scaled
      | cons hd2 rest2 =>
        have hmin_rest : ∀ k, k ≤ (hd2 :: rest2).length →
            ∀ y, IsSBBlockChain u v ((hd2 :: rest2).take k) x1 y → yMin ≤ y := by
          intro k hk y htake
          exact hmin_bs (k + 1) (by simp at hk ⊢; omega) y ⟨x1, hstep, htake⟩
        have hih := ih x1 xEnd (by simp) hrest hmin_rest
        -- Multiply `hstep_scaled` and `hih` and cancel `D2 * W1 > 0`!
        have hW1_pos : 0 < D2 * W1 := by omega
        have hmul := Nat.mul_lt_mul_of_lt_of_lt hstep_scaled hih
        let r' := (hd2 :: rest2).length
        have hS_split : sumA ((a, b) :: hd2 :: rest2) * wordS u + sumB ((a, b) :: hd2 :: rest2) * wordS v =
            (a * wordS u + b * wordS v) + (sumA (hd2 :: rest2) * wordS u + sumB (hd2 :: rest2) * wordS v) := by
          simp only [sumA, sumB, Nat.add_mul]; omega
        have hK_split : sumA ((a, b) :: hd2 :: rest2) * wordK u + sumB ((a, b) :: hd2 :: rest2) * wordK v =
            (a * wordK u + b * wordK v) + (sumA (hd2 :: rest2) * wordK u + sumB (hd2 :: rest2) * wordK v) := by
          simp only [sumA, sumB, Nat.add_mul]; omega
        have hL_eq : (2 ^ (a * wordS u + b * wordS v) * (D2 * WMin - Δ) * (D2 * W1)) *
            (2 ^ (sumA (hd2 :: rest2) * wordS u + sumB (hd2 :: rest2) * wordS v) *
              (D2 * WMin - Δ) ^ r' * (D2 * (D1 * xEnd + wordB u))) =
            (D2 * W1) * (2 ^ (sumA ((a, b) :: hd2 :: rest2) * wordS u + sumB ((a, b) :: hd2 :: rest2) * wordS v) *
              (D2 * WMin - Δ) ^ (r' + 1) * (D2 * (D1 * xEnd + wordB u))) := by
          have hpS : 2 ^ (sumA ((a, b) :: hd2 :: rest2) * wordS u + sumB ((a, b) :: hd2 :: rest2) * wordS v) =
              2 ^ (a * wordS u + b * wordS v) * 2 ^ (sumA (hd2 :: rest2) * wordS u + sumB (hd2 :: rest2) * wordS v) := by
            rw [hS_split, Nat.pow_add]
          rw [hpS, Nat.pow_succ]; ac_rfl
        have hR_eq : (3 ^ (a * wordK u + b * wordK v) * (D2 * WMin) * (D2 * W0)) *
            (3 ^ (sumA (hd2 :: rest2) * wordK u + sumB (hd2 :: rest2) * wordK v) *
              (D2 * WMin) ^ r' * (D2 * W1)) =
            (D2 * W1) * (3 ^ (sumA ((a, b) :: hd2 :: rest2) * wordK u + sumB ((a, b) :: hd2 :: rest2) * wordK v) *
              (D2 * WMin) ^ (r' + 1) * (D2 * W0)) := by
          have hpK : 3 ^ (sumA ((a, b) :: hd2 :: rest2) * wordK u + sumB ((a, b) :: hd2 :: rest2) * wordK v) =
              3 ^ (a * wordK u + b * wordK v) * 3 ^ (sumA (hd2 :: rest2) * wordK u + sumB (hd2 :: rest2) * wordK v) := by
            rw [hK_split, Nat.pow_add]
          rw [hpK, Nat.pow_succ]; ac_rfl
        rw [hL_eq, hR_eq] at hmul
        exact Nat.lt_of_mul_lt_mul_left hmul
  have hfull := hchain_prod blocks y0 y0 hne hcyc hmin_all
  exact Nat.lt_of_mul_lt_mul_right hfull

/-! ## Section 4: Theorem 18.3 — Universal Fixed-$r$ Finiteness & Explicit Unbounded-$m$ Exclusions up to $r \le 4,000$ -/

/-- Exact telescoping identity when `q = p + 1` (`1 ≤ p`): `heightExp p (p + 1) r < (p + 1)^r`. -/
theorem heightExp_succ_lt_pow_pos {p : Nat} (hp : 1 ≤ p) (r : Nat) :
    heightExp p (p + 1) r < (p + 1) ^ r := by
  have heq : heightExp p (p + 1) r + p ^ r = (p + 1) ^ r := by
    induction r with
    | zero => simp [heightExp]
    | succ r ih =>
      simp only [heightExp]
      have h1 : (p + 1) * heightExp p (p + 1) r + p ^ r + p ^ (r + 1) =
          (p + 1) * (heightExp p (p + 1) r + p ^ r) := by
        rw [Nat.mul_add, Nat.add_mul p 1 (p ^ r), Nat.one_mul, Nat.pow_succ, Nat.mul_comm (p ^ r) p]
        omega
      rw [h1, ih, Nat.pow_succ, Nat.mul_comm]
  have hp_pos : 0 < p ^ r := Nat.pow_pos (by omega)
  omega

/-- Exact monotonicity of `(lmnBitBound K + C) / K` above `K_HERCHER = 72,057,431,991`:
for EVERY `K ≥ K_HERCHER` and EVERY `C : Nat`,
`(lmnBitBound K + C) * K_HERCHER ≤ (lmnBitBound K_HERCHER + C) * K`! -/
theorem lmnBitBound_ratio_le_hercher {K C : Nat} (hK : K_HERCHER ≤ K) :
    (lmnBitBound K + C) * K_HERCHER ≤ (lmnBitBound K_HERCHER + C) * K := by
  have hK0 : K ≠ 0 := by
    have : 1 ≤ K_HERCHER := by decide
    omega
  have hlog_ge36 : 36 ≤ Nat.log2 K := by
    by_cases hge : 36 ≤ Nat.log2 K
    · exact hge
    · exfalso
      have hlt : K < 2 ^ 36 := (Nat.log2_lt hK0).mp (by omega)
      have h236 : 2 ^ 36 ≤ K_HERCHER := by decide
      omega
  have hlmn_H : lmnBitBound K_HERCHER = 40686 := by decide
  by_cases h36 : Nat.log2 K = 36
  · have hlmnK : lmnBitBound K = 40686 := by
      unfold lmnBitBound
      rw [h36]
      decide
    rw [hlmnK, hlmn_H]
    exact Nat.mul_le_mul_left _ hK
  · have h37 : 37 ≤ Nat.log2 K := by omega
    have hpowK : 2 ^ Nat.log2 K ≤ K := Nat.log2_self_le hK0
    -- Prove by induction on `d = Nat.log2 K - 37`:
    -- `((107 * (40 + d) * (40 + d)) / 4 + C) * K_HERCHER ≤ (40686 + C) * 2 ^ (37 + d)`!
    have hind : ∀ d : Nat,
        ((107 * (40 + d) * (40 + d)) / 4 + C) * K_HERCHER ≤ (40686 + C) * 2 ^ (37 + d) := by
      intro d
      induction d with
      | zero =>
        have h1 : (107 * 40 * 40 / 4) * K_HERCHER ≤ 40686 * 2 ^ 37 := by decide
        have h2 : K_HERCHER ≤ 2 ^ 37 := by decide
        have h3 : C * K_HERCHER ≤ C * 2 ^ 37 := Nat.mul_le_mul_left C h2
        rw [Nat.add_zero, Nat.add_zero, Nat.add_mul, Nat.add_mul]
        exact Nat.add_le_add h1 h3
      | succ d ih =>
        -- Compare `((107 * (41 + d)^2) / 4 + C)` against `2 * ((107 * (40 + d)^2) / 4 + C)`!
        have hstep : 107 * (40 + (d + 1)) * (40 + (d + 1)) / 4 + C ≤
            2 * (107 * (40 + d) * (40 + d) / 4 + C) := by
          let m := 40 + d
          have hsq : (m + 1) * (m + 1) ≤ 2 * (m * m) - 1 := by
            have h1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
            have hm40 : 40 ≤ m := by omega
            have h2 : 2 * m + 2 ≤ m * m := by
              calc 2 * m + 2 ≤ 3 * m := by omega
                _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
            omega
          have hmul107 : 107 * (m + 1) * (m + 1) + 4 ≤ 2 * (107 * m * m) := by
            have h1 : 107 * (m + 1) * (m + 1) = 107 * ((m + 1) * (m + 1)) := Nat.mul_assoc _ _ _
            have h2 : 2 * (107 * m * m) = 107 * (2 * (m * m)) := by ac_rfl
            rw [h1, h2]
            have h3 : 107 * ((m + 1) * (m + 1)) ≤ 107 * (2 * (m * m) - 1) :=
              Nat.mul_le_mul_left 107 hsq
            have h4 : 107 * (2 * (m * m) - 1) + 107 = 107 * (2 * (m * m)) := by
              rw [Nat.mul_sub, Nat.mul_one]
              have hpos : 1 ≤ 2 * (m * m) := by
                have : 40 ≤ m := by omega
                have : 1 ≤ m * m := Nat.mul_pos (by omega) (by omega)
                omega
              have hle : 107 ≤ 107 * (2 * (m * m)) := by
                calc 107 = 107 * 1 := (Nat.mul_one 107).symm
                  _ ≤ 107 * (2 * (m * m)) := Nat.mul_le_mul_left 107 hpos
              omega
            omega
          have hdiv : 107 * (m + 1) * (m + 1) / 4 ≤ 2 * (107 * m * m / 4) := by omega
          show 107 * (m + 1) * (m + 1) / 4 + C ≤ 2 * (107 * m * m / 4 + C)
          omega
        calc (107 * (40 + (d + 1)) * (40 + (d + 1)) / 4 + C) * K_HERCHER
            ≤ (2 * (107 * (40 + d) * (40 + d) / 4 + C)) * K_HERCHER :=
              Nat.mul_le_mul_right _ hstep
          _ = 2 * ((107 * (40 + d) * (40 + d) / 4 + C) * K_HERCHER) := Nat.mul_assoc _ _ _
          _ ≤ 2 * ((40686 + C) * 2 ^ (37 + d)) := Nat.mul_le_mul_left 2 ih
          _ = (40686 + C) * 2 ^ (37 + (d + 1)) := by
              rw [show 37 + (d + 1) = (37 + d) + 1 by omega, Nat.pow_succ,
                Nat.mul_left_comm, Nat.mul_comm 2 (2 ^ (37 + d))]
    have hspec := hind (Nat.log2 K - 37)
    have h40 : 40 + (Nat.log2 K - 37) = Nat.log2 K + 3 := by omega
    have h37d : 37 + (Nat.log2 K - 37) = Nat.log2 K := by omega
    rw [h40, h37d] at hspec
    have hlmn_eq : lmnBitBound K = 107 * (Nat.log2 K + 3) * (Nat.log2 K + 3) / 4 := by
      unfold lmnBitBound
      have hmax : max (Nat.log2 K + 3) 21 = Nat.log2 K + 3 := by omega
      simp only [hmax]
    rw [hlmn_eq, hlmn_H]
    exact Nat.le_trans hspec (Nat.mul_le_mul_left _ hpowK)

/-- Append/split characterization for `IsSBBlockChain`. -/
private theorem isSBBlockChain_append {u v : List Bool} {l1 l2 : List (Nat × Nat)} {x z : Nat} :
    IsSBBlockChain u v (l1 ++ l2) x z ↔ ∃ y, IsSBBlockChain u v l1 x y ∧ IsSBBlockChain u v l2 y z := by
  induction l1 generalizing x with
  | nil =>
    simp only [List.nil_append, IsSBBlockChain]
    constructor
    · intro h; exact ⟨x, rfl, h⟩
    · rintro ⟨y, rfl, h⟩; exact h
  | cons hd rest ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, IsSBBlockChain]
    constructor
    · rintro ⟨x1, hstep, hrest⟩
      rcases ih.mp hrest with ⟨y, h1, h2⟩
      exact ⟨y, ⟨x1, hstep, h1⟩, h2⟩
    · rintro ⟨y, ⟨x1, hstep, h1⟩, h2⟩
      exact ⟨x1, hstep, ih.mpr ⟨y, h1, h2⟩⟩

/-- Determinism of `IsSBBlockChain`: the endpoint is uniquely determined by `(l, x)`. -/
private theorem isSBBlockChain_det {u v : List Bool} {l : List (Nat × Nat)} {x y1 y2 : Nat}
    (h1 : IsSBBlockChain u v l x y1) (h2 : IsSBBlockChain u v l x y2) : y1 = y2 := by
  have hf1 := (isSBBlockChain_followsWord h1).2
  have hf2 := (isSBBlockChain_followsWord h2).2
  rw [← hf1, ← hf2]

/-- Every non-empty finite function `f : Nat → Nat` attains its minimum on `{0, ..., n - 1}`. -/
private theorem exists_min_index (f : Nat → Nat) :
    ∀ n : Nat, 1 ≤ n → ∃ jMin, jMin < n ∧ ∀ j, j < n → f jMin ≤ f j := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨0, by omega, ?_⟩
      intro j hj
      have : j = 0 := by omega
      subst this; exact Nat.le_refl _
    | succ n' =>
      rcases ih (by omega) with ⟨j0, hj0, hmin0⟩
      by_cases hcmp : f j0 ≤ f (n' + 1)
      · refine ⟨j0, by omega, ?_⟩
        intro j hj
        by_cases hj_last : j = n' + 1
        · subst hj_last; exact hcmp
        · exact hmin0 j (by omega)
      · refine ⟨n' + 1, by omega, ?_⟩
        intro j hj
        by_cases hj_last : j = n' + 1
        · subst hj_last; exact Nat.le_refl _
        · have := hmin0 j (by omega); omega

/-- Cyclic block-rotation lemma: ANY `r`-block `{u, v}`-cycle `IsSBBlockChain u v blocks y0 y0`
(`1 ≤ blocks.length`) admits a cyclic rotation `blocks'` starting at its minimum block-start `y0'`
(preserving `length`, `sumA`, `sumB`, and every block-start remaining an element of the original cycle)! -/
private theorem exists_min_block_start_rotation {u v : List Bool} {blocks : List (Nat × Nat)} {y0 : Nat}
    (hne : 1 ≤ blocks.length) (hcyc : IsSBBlockChain u v blocks y0 y0) :
    ∃ (blocks' : List (Nat × Nat)) (y0' : Nat),
      blocks'.length = blocks.length ∧
      sumA blocks' = sumA blocks ∧
      sumB blocks' = sumB blocks ∧
      IsSBBlockChain u v blocks' y0' y0' ∧
      (∀ k, k ≤ blocks'.length → ∀ y, IsSBBlockChain u v (blocks'.take k) y0' y → y0' ≤ y) ∧
      (∃ j0, j0 < blocks.length ∧ IsSBBlockChain u v (blocks.take j0) y0 y0') := by
  let f : Nat → Nat := fun j => iter collatzShort (wordS (blocksWord u v (blocks.take j))) y0
  rcases exists_min_index f blocks.length hne with ⟨jMin, hjMin_lt, hjMin_le⟩
  have hsplit : blocks = blocks.take jMin ++ blocks.drop jMin := (List.take_append_drop jMin blocks).symm
  have hcyc_split : IsSBBlockChain u v (blocks.take jMin ++ blocks.drop jMin) y0 y0 := by
    rw [← hsplit]; exact hcyc
  rcases isSBBlockChain_append.mp hcyc_split with ⟨y0', htake_j, hdrop_j⟩
  have hy0'_eq : y0' = f jMin := (isSBBlockChain_followsWord htake_j).2.symm
  let blocks' := blocks.drop jMin ++ blocks.take jMin
  have hsumA_app : ∀ l1 l2, sumA (l1 ++ l2) = sumA l1 + sumA l2 := by
    intro l1 l2
    induction l1 with
    | nil => simp [sumA]
    | cons hd r ih => rcases hd with ⟨a, b⟩; simp [sumA, ih]; omega
  have hsumB_app : ∀ l1 l2, sumB (l1 ++ l2) = sumB l1 + sumB l2 := by
    intro l1 l2
    induction l1 with
    | nil => simp [sumB]
    | cons hd r ih => rcases hd with ⟨a, b⟩; simp [sumB, ih]; omega
  have hlen' : blocks'.length = blocks.length := by
    simp only [blocks', List.length_append, List.length_drop, List.length_take]; omega
  have hsumA' : sumA blocks' = sumA blocks := by
    have h1 := hsumA_app (blocks.take jMin) (blocks.drop jMin)
    have h2 := hsumA_app (blocks.drop jMin) (blocks.take jMin)
    rw [← hsplit] at h1
    show sumA (blocks.drop jMin ++ blocks.take jMin) = sumA blocks
    omega
  have hsumB' : sumB blocks' = sumB blocks := by
    have h1 := hsumB_app (blocks.take jMin) (blocks.drop jMin)
    have h2 := hsumB_app (blocks.drop jMin) (blocks.take jMin)
    rw [← hsplit] at h1
    show sumB (blocks.drop jMin ++ blocks.take jMin) = sumB blocks
    omega
  have hcyc' : IsSBBlockChain u v blocks' y0' y0' :=
    isSBBlockChain_append.mpr ⟨y0, hdrop_j, htake_j⟩
  have hmin' : ∀ k, k ≤ blocks'.length → ∀ y, IsSBBlockChain u v (blocks'.take k) y0' y → y0' ≤ y := by
    intro k hk y htk
    have hdrop_len : (blocks.drop jMin).length = blocks.length - jMin := List.length_drop
    by_cases hk_le : k ≤ (blocks.drop jMin).length
    · -- Prefix stays inside `blocks.drop jMin`, so `y` is reached from `y0` at `jMin + k`!
      have htk_eq : blocks'.take k = (blocks.drop jMin).take k := by
        simp only [blocks', List.take_append]
        have : k - (blocks.drop jMin).length = 0 := by omega
        rw [this, List.take_zero, List.append_nil]
      rw [htk_eq] at htk
      have hcomb : IsSBBlockChain u v (blocks.take jMin ++ (blocks.drop jMin).take k) y0 y :=
        isSBBlockChain_append.mpr ⟨y0', htake_j, htk⟩
      have htake_add : blocks.take jMin ++ (blocks.drop jMin).take k = blocks.take (jMin + k) := by
        have h1 : blocks.take (jMin + k) = (blocks.take jMin ++ blocks.drop jMin).take (jMin + k) := by
          rw [← hsplit]
        rw [h1, List.take_append]
        have htl : (blocks.take jMin).length = jMin := by simp [List.length_take]; omega
        have htake_self : (blocks.take jMin).take (jMin + k) = blocks.take jMin :=
          List.take_of_length_le (by rw [htl]; omega)
        rw [htake_self, htl, Nat.add_sub_cancel_left]
      rw [htake_add] at hcomb
      by_cases hfull : jMin + k = blocks.length
      · rw [hfull, List.take_of_length_le (Nat.le_refl _)] at hcomb
        have hy_eq : y = y0 := isSBBlockChain_det hcomb hcyc
        have hf0 : y0 = f 0 := by simp [f, blocksWord, wordS]
        rw [hy0'_eq, hy_eq, hf0]
        exact hjMin_le 0 (by omega)
      · have hy_eq : y = f (jMin + k) := (isSBBlockChain_followsWord hcomb).2.symm
        rw [hy0'_eq, hy_eq]
        exact hjMin_le (jMin + k) (by omega)
    · -- Prefix crosses `y0`, reaching `y` at `k - (blocks.drop jMin).length < jMin`!
      let m := k - (blocks.drop jMin).length
      have htk_eq : blocks'.take k = blocks.drop jMin ++ blocks.take m := by
        simp only [blocks', List.take_append]
        rw [List.take_of_length_le (by omega), List.take_take]
        have : min m jMin = m := by omega
        rw [this]
      rw [htk_eq] at htk
      rcases isSBBlockChain_append.mp htk with ⟨z, hz1, hz2⟩
      have hz_eq : z = y0 := isSBBlockChain_det hz1 hdrop_j
      subst hz_eq
      have hy_eq : y = f m := (isSBBlockChain_followsWord hz2).2.symm
      rw [hy0'_eq, hy_eq]
      exact hjMin_le m (by omega)
  exact ⟨blocks', y0', hlen', hsumA', hsumB', hcyc', hmin', ⟨jMin, hjMin_lt, htake_j⟩⟩

/-- Pure-`Nat` LMN contradiction for a renormalized `r`-block `{u, v}`-cycle:
From `2^S * (M - Δ)^r < 3^K * M^r` (`M = D2 * WMin`, `r * Δ < M`) and `LMN1995_GeneralBound`:
**`M ≤ r * Δ * (2 ^ lmnBitBound K + 1)`**! -/
theorem renormalized_lmn_WMin_upper {K S r M Δ : Nat}
    (hLMN : LMN1995_GeneralBound)
    (hr : 1 ≤ r) (hK2 : 2 ≤ K) (hlt : 3 ^ K < 2 ^ S)
    (hM_gt : r * Δ < M)
    (hprod : 2 ^ S * (M - Δ) ^ r < 3 ^ K * M ^ r) :
    M < r * Δ * (2 ^ lmnBitBound K + 1) := by
  -- Bernoulli lower bound on `(M - Δ)^r`: `M^(r - 1) * (M - r * Δ) ≤ (M - Δ)^r`!
  -- Wait: prove `∀ n, n * Δ < M → M^(n - 1) * (M - n * Δ) ≤ (M - Δ)^n` (actually `M^n ≤ (M - Δ)^n + ...`!)
  -- Even cleaner: prove `∀ n, n * Δ ≤ M → M ^ n ≤ (M - Δ) ^ n + ...` -> best form:
  -- `M ^ n - n * Δ * M ^ (n - 1) ≤ (M - Δ) ^ n`, i.e., `M ^ (n - 1) * (M - n * Δ) ≤ (M - Δ) ^ n`!
  have hbern : ∀ n, 1 ≤ n → n * Δ ≤ M → M ^ (n - 1) * (M - n * Δ) ≤ (M - Δ) ^ n := by
    intro n hn1 hnM
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp
      | succ n' =>
        have hih := ih (by omega) (by rw [Nat.add_mul, Nat.one_mul] at hnM; omega)
        have hstep : M ^ (n' + 1) * (M - (n' + 2) * Δ) ≤ M ^ n' * (M - (n' + 1) * Δ) * (M - Δ) := by
          have h1 : M ^ (n' + 1) * (M - (n' + 2) * Δ) = M ^ n' * (M * (M - (n' + 2) * Δ)) := by
            rw [Nat.pow_succ]; ac_rfl
          have h2 : M ^ n' * (M - (n' + 1) * Δ) * (M - Δ) = M ^ n' * ((M - (n' + 1) * Δ) * (M - Δ)) :=
            Nat.mul_assoc _ _ _
          rw [h1, h2]
          apply Nat.mul_le_mul_left (M ^ n')
          -- Need: `M * (M - (n'+2)*Δ) ≤ (M - (n'+1)*Δ) * (M - Δ)`!
          -- Expand: `M^2 - (n'+2)*Δ*M ≤ M^2 - (n'+2)*Δ*M + (n'+1)*Δ^2`!
          rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_sub, Nat.mul_sub]
          have hnM' : (n' + 2) * Δ ≤ M := hnM
          have ha : M * ((n' + 2) * Δ) = (n' + 1) * Δ * M + M * Δ := by
            have h2 : (n' + 2) * Δ = (n' + 1) * Δ + Δ := Nat.succ_mul (n' + 1) Δ
            rw [h2, Nat.mul_add, Nat.mul_comm M ((n' + 1) * Δ)]
          have hb : (n' + 1) * Δ * Δ ≤ (n' + 1) * Δ * M :=
            Nat.mul_le_mul_left _ (by
              have h1 : 1 * Δ ≤ (n' + 2) * Δ := Nat.mul_le_mul_right Δ (by omega)
              rw [Nat.one_mul] at h1
              exact Nat.le_trans h1 hnM')
          have hc : (n' + 1) * Δ * M ≤ M * M :=
            Nat.mul_le_mul_right M (Nat.le_trans (Nat.mul_le_mul_right Δ (by omega)) hnM')
          have hd : M * Δ ≤ M * M - (n' + 1) * Δ * M := by
            have h1 : (n' + 1) * Δ * M + M * Δ = (n' + 2) * Δ * M := by
              rw [Nat.succ_mul (n' + 1) Δ, Nat.mul_comm M Δ, ← Nat.add_mul]
            have h2 : (n' + 2) * Δ * M ≤ M * M := Nat.mul_le_mul_right M hnM'
            omega
          rw [ha]
          omega
        calc M ^ (n' + 1) * (M - (n' + 2) * Δ)
            ≤ M ^ n' * (M - (n' + 1) * Δ) * (M - Δ) := hstep
          _ ≤ (M - Δ) ^ (n' + 1) * (M - Δ) := Nat.mul_le_mul_right _ hih
          _ = (M - Δ) ^ (n' + 2) := (Nat.pow_succ (M - Δ) (n' + 1)).symm
  have hb := hbern r hr (Nat.le_of_lt hM_gt)
  -- Substitute `M^(r - 1) * (M - r*Δ) ≤ (M - Δ)^r` into `hprod` and cancel `M^(r - 1) > 0`!
  have h1 : 2 ^ S * (M - r * Δ) < 3 ^ K * M := by
    have hmul : M ^ (r - 1) * (2 ^ S * (M - r * Δ)) < M ^ (r - 1) * (3 ^ K * M) := by
      have hL : M ^ (r - 1) * (2 ^ S * (M - r * Δ)) = 2 ^ S * (M ^ (r - 1) * (M - r * Δ)) := by ac_rfl
      have hR : M ^ (r - 1) * (3 ^ K * M) = 3 ^ K * M ^ r := by
        have hpM : M ^ (r - 1) * M = M ^ r := by
          rw [← Nat.pow_succ]; congr 1; omega
        rw [← hpM]; ac_rfl
      rw [hL, hR]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2 ^ S) hb) hprod
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- From `2^S * (M - r*Δ) < 3^K * M`, get `(2^S - 3^K) * (M - r*Δ) < 3^K * (r*Δ)`!
  have h2 : (2 ^ S - 3 ^ K) * (M - r * Δ) < 3 ^ K * (r * Δ) := by
    rw [Nat.sub_mul]
    have hle1 : 3 ^ K * (M - r * Δ) ≤ 2 ^ S * (M - r * Δ) := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    have h3 : 3 ^ K * (M - r * Δ) + 3 ^ K * (r * Δ) = 3 ^ K * M := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hM_gt)]
    omega
  -- Combine with `hLMN K S hK2 hlt`: `3^K ≤ (2^S - 3^K) * 2^(lmnBitBound K)`!
  have hlmn := hLMN K S hK2 hlt
  have h3 : (2 ^ S - 3 ^ K) * (M - r * Δ) < (2 ^ S - 3 ^ K) * (r * Δ * 2 ^ lmnBitBound K) := by
    calc (2 ^ S - 3 ^ K) * (M - r * Δ)
        < 3 ^ K * (r * Δ) := h2
      _ ≤ ((2 ^ S - 3 ^ K) * 2 ^ lmnBitBound K) * (r * Δ) := Nat.mul_le_mul_right _ hlmn
      _ = (2 ^ S - 3 ^ K) * (r * Δ * 2 ^ lmnBitBound K) := by ac_rfl
  have h4 : M - r * Δ < r * Δ * 2 ^ lmnBitBound K := Nat.lt_of_mul_lt_mul_left h3
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Master Pure-`Nat` Renormalized $r$-Block Contradiction Engine (Theorem 18.3):
Given ANY concrete straddling Stern–Brocot pair `(u, v)` with:
- `cA := 306 * S_v - 485 * K_v ≥ 1` (exact lower bound on `306 * A ≥ cA * K` from `306 * S < 485 * K`!),
- `p ≥ 1` with `3^(p * K_u) ≤ 2^((p + 1) * S_u)` and `4 * (p + 1)^p < 11 * p^p`,
- `r = k * p` (`k ≥ 1`, `r_act ≤ r`),
- `K_H = 72,057,431,991` (from Hercher's bound under `2^68 ≤ tMin`!),
if `306 * 11^k * p * (40686 + extraBits) < 4^k * cA * S_u * K_H` (where `r * Δ < 2^extraBits`),
then NO non-trivial `r_act`-block `{u, v}`-cycle (`1 ≤ r_act ≤ k * p`) can exist under
`LMN1995_GeneralBound` + `2^68 ≤ tMin`! -/
theorem theorem_18_3_master_renormalized_exclusion
    (hLMN : LMN1995_GeneralBound)
    {u v : List Bool} (hp : IsSternBrocotPair u v)
    (hu_neg : 2 ^ wordS u < 3 ^ wordK u)
    (hv_pos : 3 ^ wordK v < 2 ^ wordS v)
    {p k extraBits : Nat} (hp1 : 1 ≤ p) (_hk1 : 1 ≤ k) (hextra_le : extraBits ≤ 68)
    (h32 : 3 ^ (p * wordK u) ≤ 2 ^ ((p + 1) * wordS u))
    (h411 : 4 * (p + 1) ^ p < 11 * p ^ p)
    (hcA_pos : 485 * wordK v < 306 * wordS v)
    (hxv_small : wordB v < (2 ^ wordS v - 3 ^ wordK v) * 2 ^ 68)
    (hDelta_bits : (k * p) * (wordB u * (2 ^ wordS v - 3 ^ wordK v) +
        wordB v * (3 ^ wordK u - 2 ^ wordS u)) < 2 ^ extraBits)
    (hcheck : 306 * 11 ^ k * p * (lmnBitBound K_HERCHER + extraBits + 1) <
        4 ^ k * (306 * wordS v - 485 * wordK v) * wordS u * K_HERCHER)
    {tMin S y0 : Nat} {blocks : List (Nat × Nat)}
    (ht68 : 2 ^ 68 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hr_pos : 1 ≤ blocks.length) (hr_le : blocks.length ≤ k * p)
    (hS_eq : wordS (blocksWord u v blocks) = S)
    (hchain : IsSBBlockChain u v blocks y0 y0)
    (hy_ge_tMin : ∀ j, j < S → tMin ≤ iter collatzShort j y0)
    (hy0_eq_per : iter collatzShort S y0 = y0)
    (hK_eq : wordK (blocksWord u v blocks) = oddStepsCount S tMin) : False := by
  -- Step 1: Extract `K_HERCHER ≤ K` from Theorem 13.2(b)!
  have ht2 : 2 ≤ tMin := Nat.le_trans (by decide : 2 ≤ 2 ^ 68) ht68
  rcases theorem_13_2_hercher_arbitrary_cycle_record ht68 hcyc with ⟨hK_H, _⟩
  rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨hK1, h3lt2, hprod_K⟩
  let K := oddStepsCount S tMin
  -- Step 2: Prove `306 * S < 485 * K` from `hprod_K` + `tr_p3_306_up` + `2^68 ≤ tMin`!
  have h306S_lt_485K : 306 * S < 485 * K := by
    have hmargin306 : (1000 + 1) * 3 ^ 306 < 1000 * 2 ^ 485 :=
      cert_margin_pow3_lt_pow2_of_trace (tr := tr_p3_306_up) (mF := m_p3_306_up) (eF := e_p3_306_up)
        (by decide) (by decide) (by decide)
    have htMin307 : 307 ≤ 3 * tMin := by
      have h307 : 307 ≤ 2 ^ 68 := by decide
      omega
    have hbern306 := nat_bernoulli_upper (M := 3 * tMin) (n := 306) (by omega)
    have hbase : 3 ^ 306 * (3 * tMin + 1) ^ 306 < 2 ^ 485 * (3 * tMin) ^ 306 := by
      have hsub_pos : 0 < 3 * tMin - 306 := by omega
      have hmul_lt : (3 * tMin - 306) * (3 ^ 306 * (3 * tMin + 1) ^ 306) <
          (3 * tMin - 306) * (2 ^ 485 * (3 * tMin) ^ 306) := by
        have hstep1 : 1000 * (3 * tMin) ≤ (1000 + 1) * (3 * tMin - 306) := by
          have h1001 : 1001 * 306 ≤ 2 ^ 68 := by decide
          omega
        have h1 : (3 * tMin - 306) * (3 ^ 306 * (3 * tMin + 1) ^ 306) =
            3 ^ 306 * ((3 * tMin + 1) ^ 306 * (3 * tMin - 306)) := by
          rw [Nat.mul_left_comm, Nat.mul_comm (3 * tMin - 306)]
        have h2 : 3 ^ 306 * (3 * tMin) ^ 307 = (3 ^ 306 * (3 * tMin)) * (3 * tMin) ^ 306 := by
          rw [Nat.pow_succ (3 * tMin) 306, Nat.mul_comm ((3 * tMin) ^ 306), ← Nat.mul_assoc]
        have h3 : (2 ^ 485 * (3 * tMin - 306)) * (3 * tMin) ^ 306 =
            (3 * tMin - 306) * (2 ^ 485 * (3 * tMin) ^ 306) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ 485)]
        have hmid : 3 ^ 306 * (3 * tMin) < 2 ^ 485 * (3 * tMin - 306) := by
          have h1000 : 1000 * (3 ^ 306 * (3 * tMin)) < 1000 * (2 ^ 485 * (3 * tMin - 306)) := by
            have ha : 1000 * (3 ^ 306 * (3 * tMin)) = 3 ^ 306 * (1000 * (3 * tMin)) :=
              Nat.mul_left_comm 1000 (3 ^ 306) (3 * tMin)
            have hb : 3 ^ 306 * ((1000 + 1) * (3 * tMin - 306)) =
                ((1000 + 1) * 3 ^ 306) * (3 * tMin - 306) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ 306) (1000 + 1)]
            have hc : (1000 * 2 ^ 485) * (3 * tMin - 306) = 1000 * (2 ^ 485 * (3 * tMin - 306)) :=
              Nat.mul_assoc 1000 (2 ^ 485) (3 * tMin - 306)
            rw [ha]
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (3 ^ 306) hstep1)
              (by rw [hb, ← hc]; exact Nat.mul_lt_mul_of_pos_right hmargin306 hsub_pos)
          exact Nat.lt_of_mul_lt_mul_left h1000
        calc (3 * tMin - 306) * (3 ^ 306 * (3 * tMin + 1) ^ 306)
            = 3 ^ 306 * ((3 * tMin + 1) ^ 306 * (3 * tMin - 306)) := h1
          _ ≤ 3 ^ 306 * (3 * tMin) ^ 307 := Nat.mul_le_mul_left _ hbern306
          _ = (3 ^ 306 * (3 * tMin)) * (3 * tMin) ^ 306 := h2
          _ < (2 ^ 485 * (3 * tMin - 306)) * (3 * tMin) ^ 306 :=
              Nat.mul_lt_mul_of_pos_right hmid (Nat.pow_pos (by omega))
          _ = (3 * tMin - 306) * (2 ^ 485 * (3 * tMin) ^ 306) := h3
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    have hpow306 : (2 ^ S * (3 * tMin) ^ K) ^ 306 < (3 ^ K * (3 * tMin + 1) ^ K) ^ 306 :=
      pow_mul_lt_of_lt (by decide : 1 ≤ 306) hprod_K
    have hpowK : (3 ^ 306 * (3 * tMin + 1) ^ 306) ^ K < (2 ^ 485 * (3 * tMin) ^ 306) ^ K :=
      pow_mul_lt_of_lt hK1 hbase
    have h2lt : 2 ^ (306 * S) * (3 * tMin) ^ (306 * K) < 2 ^ (485 * K) * (3 * tMin) ^ (306 * K) := by
      have hL : (2 ^ S * (3 * tMin) ^ K) ^ 306 = 2 ^ (306 * S) * (3 * tMin) ^ (306 * K) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm S 306, Nat.mul_comm K 306]
      have hM : (3 ^ K * (3 * tMin + 1) ^ K) ^ 306 = (3 ^ 306 * (3 * tMin + 1) ^ 306) ^ K := by
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
          Nat.mul_comm K 306]
      have hR : (2 ^ 485 * (3 * tMin) ^ 306) ^ K = 2 ^ (485 * K) * (3 * tMin) ^ (306 * K) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      rw [← hL, ← hR]
      exact Nat.lt_trans hpow306 (by rw [hM]; exact hpowK)
    have hpow2_lt : 2 ^ (306 * S) < 2 ^ (485 * K) := Nat.lt_of_mul_lt_mul_right h2lt
    by_cases hlt' : 306 * S < 485 * K
    · exact hlt'
    · exfalso
      exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega : 485 * K ≤ 306 * S)) hpow2_lt
  -- Step 3: Exact unimodular lower bound `(306 * S_v - 485 * K_v) * K ≤ 306 * sumA blocks`!
  rcases theorem_17_1_stern_brocot_determinant hp with ⟨hKu, hSu, hSv, hdet, _⟩
  rcases blocksWord_counts u v blocks with ⟨hKb, hSb⟩
  rw [hK_eq] at hKb
  rw [hS_eq] at hSb
  have hA_eq : sumA blocks + wordK v * S = wordS v * K := by
    have h1 : wordS v * K = sumA blocks * (wordS v * wordK u) + sumB blocks * (wordS v * wordK v) := by
      dsimp only [K]; rw [hKb, Nat.mul_add]; ac_rfl
    have h2 : wordK v * S = sumA blocks * (wordK v * wordS u) + sumB blocks * (wordS v * wordK v) := by
      rw [hSb, Nat.mul_add]; ac_rfl
    rw [h1, h2, hdet, Nat.mul_add, Nat.mul_one]
    omega
  have h306A_ge : (306 * wordS v - 485 * wordK v) * K ≤ 306 * sumA blocks := by
    have h1 : 306 * sumA blocks + wordK v * (306 * S) = 306 * wordS v * K := by
      have hm := congrArg (306 * ·) hA_eq
      rw [Nat.mul_add] at hm
      have ha : 306 * (wordK v * S) = wordK v * (306 * S) := by ac_rfl
      have hb : 306 * (wordS v * K) = 306 * wordS v * K := by ac_rfl
      omega
    have h2 : wordK v * (306 * S) ≤ wordK v * (485 * K) :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt h306S_lt_485K)
    have h3 : (306 * wordS v - 485 * wordK v) * K + wordK v * (485 * K) = 306 * wordS v * K := by
      rw [Nat.sub_mul]
      have ha : wordK v * (485 * K) = 485 * wordK v * K := by ac_rfl
      have hb : 485 * wordK v * K ≤ 306 * wordS v * K := Nat.mul_le_mul_right K (Nat.le_of_lt hcA_pos)
      omega
    omega
  -- Step 4: Rotate `blocks` to its minimum block-start `y0'`!
  rcases exists_min_block_start_rotation hr_pos hchain with
    ⟨blocks', y0', hlen', hsumA', hsumB', hcyc', hmin', ⟨j0, hj0_lt, htake_j0⟩⟩
  have hy0'_ge_tMin : tMin ≤ y0' := by
    have hfw := isSBBlockChain_followsWord htake_j0
    have hS1 : 1 ≤ S := hcyc.1
    rw [← hfw.2, iter_mod_period hS1 hy0_eq_per]
    exact hy_ge_tMin (wordS (blocksWord u v (blocks.take j0)) % S) (Nat.mod_lt _ (by omega))
  -- Step 5: Combine Theorem 18.2(b) (Height Bound), Theorem 18.2(c) (Product Bound), and LMN!
  let D1 := 3 ^ wordK u - 2 ^ wordS u
  let D2 := 2 ^ wordS v - 3 ^ wordK v
  let Δ := wordB u * D2 + wordB v * D1
  let W0 := D1 * y0' + wordB u
  let M := D2 * W0
  let r := blocks'.length
  have hr1 : 1 ≤ r := by show 1 ≤ blocks'.length; omega
  have hr_kp : r ≤ k * p := by show blocks'.length ≤ k * p; omega
  have hD1_pos : 1 ≤ D1 := by omega
  have hD2_pos : 1 ≤ D2 := by omega
  have hy0'_above : wordB v < D2 * y0' := by
    have h1 : 2 ^ 68 ≤ y0' := Nat.le_trans ht68 hy0'_ge_tMin
    exact Nat.lt_of_lt_of_le hxv_small (Nat.mul_le_mul_left D2 h1)
  have hall_above : ∀ j, j ≤ blocks'.length →
      ∀ y, IsSBBlockChain u v (blocks'.take j) y0' y → wordB v < D2 * y := by
    intro j hj y htk
    exact Nat.lt_of_lt_of_le hy0'_above (Nat.mul_le_mul_left D2 (hmin' j hj y htk))
  -- Theorem 18.2(b): `2^(p^(r - 1) * (sumA blocks' * wordS u)) ≤ W0 ^ heightExp p (p + 1) r`
  have hH := theorem_18_2_renormalized_height_bound hp hu_neg hv_pos hp1 (by omega : p ≤ p + 1)
    h32 blocks' y0' y0' hcyc' hall_above
  -- Theorem 18.2(c): `2^S * (M - Δ)^r < 3^K * M^r`
  have hP := theorem_18_2_renormalized_product_bound hp hu_neg hv_pos blocks' y0' y0'
    hr1 hcyc' hy0'_above hmin'
  have hK'_eq : sumA blocks' * wordK u + sumB blocks' * wordK v = K := by
    rw [hsumA', hsumB']; exact hKb.symm
  have hS'_eq : sumA blocks' * wordS u + sumB blocks' * wordS v = S := by
    rw [hsumA', hsumB']; exact hSb.symm
  rw [hK'_eq, hS'_eq] at hP
  -- Upper bound `M < 2^(lmnBitBound K + extraBits + 1)` via `renormalized_lmn_WMin_upper`!
  have hrDelta_lt : r * Δ < 2 ^ extraBits := by
    have hle : r * Δ ≤ (k * p) * Δ := Nat.mul_le_mul_right Δ hr_kp
    exact Nat.lt_of_le_of_lt hle hDelta_bits
  have hM_ge68 : 2 ^ 68 ≤ M := by
    have h1 : 2 ^ 68 ≤ y0' := Nat.le_trans ht68 hy0'_ge_tMin
    have h2 : y0' ≤ W0 := by
      show y0' ≤ D1 * y0' + wordB u
      have : 1 * y0' ≤ D1 * y0' := Nat.mul_le_mul_right y0' hD1_pos
      omega
    have h3 : W0 ≤ M := by
      show W0 ≤ D2 * W0
      have : 1 * W0 ≤ D2 * W0 := Nat.mul_le_mul_right W0 hD2_pos
      omega
    omega
  have hM_gt : r * Δ < M :=
    Nat.lt_of_lt_of_le hrDelta_lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) hextra_le) hM_ge68)
  have hK2 : 2 ≤ K := by
    have : 2 ≤ K_HERCHER := by decide
    exact Nat.le_trans this hK_H
  have hM_up := renormalized_lmn_WMin_upper hLMN hr1 hK2 h3lt2 hM_gt hP
  let E := lmnBitBound K + extraBits + 1
  have hM_lt_pow2 : M < 2 ^ E := by
    have h1 : 2 ^ lmnBitBound K + 1 ≤ 2 ^ (lmnBitBound K + 1) := by
      rw [Nat.pow_succ]; have := Nat.two_pow_pos (lmnBitBound K); omega
    have h2 : r * Δ * (2 ^ lmnBitBound K + 1) < 2 ^ extraBits * 2 ^ (lmnBitBound K + 1) := by
      calc r * Δ * (2 ^ lmnBitBound K + 1)
          ≤ r * Δ * 2 ^ (lmnBitBound K + 1) := Nat.mul_le_mul_left _ h1
        _ < 2 ^ extraBits * 2 ^ (lmnBitBound K + 1) :=
            Nat.mul_lt_mul_of_pos_right hrDelta_lt (Nat.two_pow_pos _)
    have h3 : 2 ^ extraBits * 2 ^ (lmnBitBound K + 1) = 2 ^ E := by
      rw [← Nat.pow_add]; congr 1; show extraBits + (lmnBitBound K + 1) = lmnBitBound K + extraBits + 1; omega
    exact Nat.lt_trans hM_up (h3 ▸ h2)
  -- Step 6: Chain `2^(p^(r-1) * (A * Su)) ≤ W0^(heightExp p (p+1) r) < (2^E)^((p+1)^r) = 2^(E * (p+1)^r)`!
  have hW0_le_M : W0 ≤ M := by
    show W0 ≤ D2 * W0
    have : 1 * W0 ≤ D2 * W0 := Nat.mul_le_mul_right W0 hD2_pos
    omega
  have hhe_lt : heightExp p (p + 1) r < (p + 1) ^ r := heightExp_succ_lt_pow_pos hp1 r
  have hpow2_chain : 2 ^ (p ^ (r - 1) * (sumA blocks * wordS u)) < 2 ^ (E * (p + 1) ^ r) := by
    rw [← hsumA']
    have hW0_lt : W0 < 2 ^ E := Nat.lt_of_le_of_lt hW0_le_M hM_lt_pow2
    have h1 : W0 ^ heightExp p (p + 1) r ≤ (2 ^ E) ^ heightExp p (p + 1) r :=
      Nat.pow_le_pow_left (Nat.le_of_lt hW0_lt) _
    have h2 : (2 ^ E) ^ heightExp p (p + 1) r < (2 ^ E) ^ ((p + 1) ^ r) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      have hEpos : 1 ≤ E := by show 1 ≤ lmnBitBound K + extraBits + 1; omega
      have hexp_lt : E * heightExp p (p + 1) r < E * (p + 1) ^ r :=
        Nat.mul_lt_mul_of_pos_left hhe_lt (by omega)
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt
    have h3 : (2 ^ E) ^ ((p + 1) ^ r) = 2 ^ (E * (p + 1) ^ r) := (Nat.pow_mul 2 E ((p + 1) ^ r)).symm
    exact Nat.lt_of_le_of_lt (Nat.le_trans hH h1) (h3 ▸ h2)
  have hexp_bound : p ^ (r - 1) * (sumA blocks * wordS u) < E * (p + 1) ^ r := by
    by_cases hlt' : p ^ (r - 1) * (sumA blocks * wordS u) < E * (p + 1) ^ r
    · exact hlt'
    · exfalso
      exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega)) hpow2_chain
  -- Step 7: Lift `r → k * p` and apply `4^k * (p+1)^(k*p) ≤ 11^k * p^(k*p)`!
  have hpr_bound : p ^ (k * p) * (sumA blocks * wordS u) < p * E * (p + 1) ^ (k * p) := by
    have hmul_p : p ^ r * (sumA blocks * wordS u) < p * E * (p + 1) ^ r := by
      have h1 := Nat.mul_lt_mul_of_pos_left hexp_bound (by omega : 0 < p)
      have hL : p * (p ^ (r - 1) * (sumA blocks * wordS u)) = p ^ r * (sumA blocks * wordS u) := by
        have hp_eq : p ^ (r - 1) * p = p ^ r := by
          rw [← Nat.pow_succ]; congr 1; omega
        rw [← hp_eq]; ac_rfl
      have hR : p * (E * (p + 1) ^ r) = p * E * (p + 1) ^ r := (Nat.mul_assoc p E _).symm
      rw [hL, hR] at h1
      exact h1
    have hmul_rem := Nat.mul_lt_mul_of_pos_left hmul_p (Nat.pow_pos (by omega : 0 < p) (n := k * p - r))
    have hL : p ^ (k * p - r) * (p ^ r * (sumA blocks * wordS u)) = p ^ (k * p) * (sumA blocks * wordS u) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hr_kp]
    have hR : p ^ (k * p - r) * (p * E * (p + 1) ^ r) ≤ p * E * (p + 1) ^ (k * p) := by
      have h1 : p ^ (k * p - r) * (p * E * (p + 1) ^ r) = p * E * ((p + 1) ^ r * p ^ (k * p - r)) := by ac_rfl
      rw [h1]
      apply Nat.mul_le_mul_left (p * E)
      have hle_p : p ^ (k * p - r) ≤ (p + 1) ^ (k * p - r) := Nat.pow_le_pow_left (by omega) _
      calc (p + 1) ^ r * p ^ (k * p - r)
          ≤ (p + 1) ^ r * (p + 1) ^ (k * p - r) := Nat.mul_le_mul_left _ hle_p
        _ = (p + 1) ^ (k * p) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hr_kp]
    rw [hL] at hmul_rem
    exact Nat.lt_of_lt_of_le hmul_rem hR
  have h411k : 4 ^ k * (p + 1) ^ (k * p) ≤ 11 ^ k * p ^ (k * p) := by
    have h1 := Nat.pow_le_pow_left (Nat.le_of_lt h411) k
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p k] at h1
    exact h1
  have hlinear_A : 4 ^ k * (306 * sumA blocks) * wordS u < 306 * 11 ^ k * p * E := by
    have hmul : p ^ (k * p) * (4 ^ k * (306 * sumA blocks) * wordS u) <
        p ^ (k * p) * (306 * 11 ^ k * p * E) := by
      have h1 : p ^ (k * p) * (4 ^ k * (306 * sumA blocks) * wordS u) =
          (306 * 4 ^ k) * (p ^ (k * p) * (sumA blocks * wordS u)) := by ac_rfl
      rw [h1]
      have hpos306 : 0 < 306 * 4 ^ k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      calc (306 * 4 ^ k) * (p ^ (k * p) * (sumA blocks * wordS u))
          < (306 * 4 ^ k) * (p * E * (p + 1) ^ (k * p)) := Nat.mul_lt_mul_of_pos_left hpr_bound hpos306
        _ = (306 * p * E) * (4 ^ k * (p + 1) ^ (k * p)) := by ac_rfl
        _ ≤ (306 * p * E) * (11 ^ k * p ^ (k * p)) := Nat.mul_le_mul_left _ h411k
        _ = p ^ (k * p) * (306 * 11 ^ k * p * E) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Step 8: Substitute `h306A_ge` and `lmnBitBound_ratio_le_hercher` to contradict `hcheck`!
  have hK_lt : 4 ^ k * (306 * wordS v - 485 * wordK v) * wordS u * K < 306 * 11 ^ k * p * E := by
    have hle : 4 ^ k * (306 * wordS v - 485 * wordK v) * wordS u * K ≤
        4 ^ k * (306 * sumA blocks) * wordS u := by
      have ha : 4 ^ k * (306 * wordS v - 485 * wordK v) * wordS u * K =
          (4 ^ k * wordS u) * ((306 * wordS v - 485 * wordK v) * K) := by ac_rfl
      have hb : 4 ^ k * (306 * sumA blocks) * wordS u = (4 ^ k * wordS u) * (306 * sumA blocks) := by ac_rfl
      rw [ha, hb]
      exact Nat.mul_le_mul_left _ h306A_ge
    exact Nat.lt_of_le_of_lt hle hlinear_A
  have hratio := lmnBitBound_ratio_le_hercher (K := K) (C := extraBits + 1) hK_H
  have hfinal : K * (4 ^ k * (306 * wordS v - 485 * wordK v) * wordS u * K_HERCHER) <
      K * (306 * 11 ^ k * p * (lmnBitBound K_HERCHER + extraBits + 1)) := by
    have hL : K * (4 ^ k * (306 * wordS v - 485 * wordK v) * wordS u * K_HERCHER) =
        K_HERCHER * (4 ^ k * (306 * wordS v - 485 * wordK v) * wordS u * K) := by ac_rfl
    have hKH_pos : 0 < K_HERCHER := by decide
    rw [hL]
    calc K_HERCHER * (4 ^ k * (306 * wordS v - 485 * wordK v) * wordS u * K)
        < K_HERCHER * (306 * 11 ^ k * p * E) := Nat.mul_lt_mul_of_pos_left hK_lt hKH_pos
      _ = (306 * 11 ^ k * p) * ((lmnBitBound K + (extraBits + 1)) * K_HERCHER) := by
          show K_HERCHER * (306 * 11 ^ k * p * (lmnBitBound K + extraBits + 1)) = _; ac_rfl
      _ ≤ (306 * 11 ^ k * p) * ((lmnBitBound K_HERCHER + (extraBits + 1)) * K) :=
          Nat.mul_le_mul_left _ hratio
      _ = K * (306 * 11 ^ k * p * (lmnBitBound K_HERCHER + extraBits + 1)) := by
          have : lmnBitBound K_HERCHER + (extraBits + 1) = lmnBitBound K_HERCHER + extraBits + 1 := by omega
          rw [this]; ac_rfl
  have hcontra := Nat.lt_of_mul_lt_mul_left hfinal
  omega

/-! ### Theorem 18.3(a): Universal Fixed-$r$ Upper Bound at Every Stern–Brocot Depth -/

/-- **Theorem 18.3(a) (Universal Fixed-$r$ Finiteness Inequality at Every Stern–Brocot Depth):**
For EVERY straddling Stern–Brocot pair `(u, v)` at arbitrary depth `d ≥ 0`, EVERY `1 ≤ p ≤ q`
with `3^(p * K_u) ≤ 2^(q * S_u)`, and EVERY `r`-block `{u, v}`-cycle (`1 ≤ r`) whose minimum
block-start `yMin` satisfies `wordB v < D2 * yMin` and `r * Δ < D2 * (D1 * yMin + wordB u)`,
`LMN1995_GeneralBound` forces the explicit polynomial-vs-linear ceiling:
**`p^(r - 1) * (sumA blocks * wordS u) < (lmnBitBound K + Nat.log2 (r * Δ) + 2) * heightExp p q r`**!
Since `sumA blocks` grows linearly in `K` while `lmnBitBound K = O((log K)^2)`, ONLY finitely many
`r`-block `{u, v}`-cycles can exist at ANY depth of the infinite Stern–Brocot tree! -/
theorem theorem_18_3_universal_fixed_r_bound
    (hLMN : LMN1995_GeneralBound)
    {u v : List Bool} (hp : IsSternBrocotPair u v)
    (hu_neg : 2 ^ wordS u < 3 ^ wordK u)
    (hv_pos : 3 ^ wordK v < 2 ^ wordS v)
    {p q : Nat} (hp1 : 1 ≤ p) (hpq : p ≤ q)
    (h32 : 3 ^ (p * wordK u) ≤ 2 ^ (q * wordS u))
    {blocks : List (Nat × Nat)} {y0 : Nat}
    (hr_pos : 1 ≤ blocks.length)
    (hcyc : IsSBBlockChain u v blocks y0 y0)
    (hK2 : 2 ≤ sumA blocks * wordK u + sumB blocks * wordK v)
    (h3lt2 : 3 ^ (sumA blocks * wordK u + sumB blocks * wordK v) <
             2 ^ (sumA blocks * wordS u + sumB blocks * wordS v))
    (habove_all : ∀ j, j ≤ blocks.length →
      ∀ y, IsSBBlockChain u v (blocks.take j) y0 y →
        wordB v < (2 ^ wordS v - 3 ^ wordK v) * y ∧
        blocks.length * (wordB u * (2 ^ wordS v - 3 ^ wordK v) +
          wordB v * (3 ^ wordK u - 2 ^ wordS u)) <
          (2 ^ wordS v - 3 ^ wordK v) * ((3 ^ wordK u - 2 ^ wordS u) * y + wordB u)) :
    let K := sumA blocks * wordK u + sumB blocks * wordK v
    let r := blocks.length
    let Δ := wordB u * (2 ^ wordS v - 3 ^ wordK v) + wordB v * (3 ^ wordK u - 2 ^ wordS u)
    p ^ (r - 1) * (sumA blocks * wordS u) <
      (lmnBitBound K + (Nat.log2 (r * Δ) + 1) + 1) * heightExp p q r := by
  intro K r Δ
  rcases exists_min_block_start_rotation hr_pos hcyc with
    ⟨blocks', y0', hlen', hsumA', hsumB', hcyc', hmin', ⟨j0, hj0_lt, htake_j0⟩⟩
  rcases habove_all j0 (by omega) y0' htake_j0 with ⟨hy0'_above, hM_gt⟩
  let D1 := 3 ^ wordK u - 2 ^ wordS u
  let D2 := 2 ^ wordS v - 3 ^ wordK v
  let W0 := D1 * y0' + wordB u
  let M := D2 * W0
  have hD2_pos : 1 ≤ D2 := by omega
  have hall_above' : ∀ j, j ≤ blocks'.length →
      ∀ y, IsSBBlockChain u v (blocks'.take j) y0' y → wordB v < D2 * y := by
    intro j hj y htk
    exact Nat.lt_of_lt_of_le hy0'_above (Nat.mul_le_mul_left D2 (hmin' j hj y htk))
  have hH := theorem_18_2_renormalized_height_bound hp hu_neg hv_pos hp1 hpq
    h32 blocks' y0' y0' hcyc' hall_above'
  have hP := theorem_18_2_renormalized_product_bound hp hu_neg hv_pos blocks' y0' y0'
    (by omega) hcyc' hy0'_above hmin'
  rw [hlen', hsumA'] at hH
  rw [hlen', hsumA', hsumB'] at hP
  have hM_up := renormalized_lmn_WMin_upper hLMN hr_pos hK2 h3lt2 hM_gt hP
  have hrDelta_lt : r * Δ < 2 ^ (Nat.log2 (r * Δ) + 1) := by
    by_cases hz : r * Δ = 0
    · rw [hz]; decide
    · exact (Nat.log2_lt hz).mp (Nat.lt_succ_self _)
  let E := lmnBitBound K + (Nat.log2 (r * Δ) + 1) + 1
  have hM_lt_pow2 : M < 2 ^ E := by
    have h1 : 2 ^ lmnBitBound K + 1 ≤ 2 ^ (lmnBitBound K + 1) := by
      rw [Nat.pow_succ]; have := Nat.two_pow_pos (lmnBitBound K); omega
    have h2 : r * Δ * (2 ^ lmnBitBound K + 1) < 2 ^ (Nat.log2 (r * Δ) + 1) * 2 ^ (lmnBitBound K + 1) := by
      calc r * Δ * (2 ^ lmnBitBound K + 1)
          ≤ r * Δ * 2 ^ (lmnBitBound K + 1) := Nat.mul_le_mul_left _ h1
        _ < 2 ^ (Nat.log2 (r * Δ) + 1) * 2 ^ (lmnBitBound K + 1) :=
            Nat.mul_lt_mul_of_pos_right hrDelta_lt (Nat.two_pow_pos _)
    have h3 : 2 ^ (Nat.log2 (r * Δ) + 1) * 2 ^ (lmnBitBound K + 1) = 2 ^ E := by
      rw [← Nat.pow_add]; congr 1
      show (Nat.log2 (r * Δ) + 1) + (lmnBitBound K + 1) = lmnBitBound K + (Nat.log2 (r * Δ) + 1) + 1; omega
    exact Nat.lt_trans hM_up (h3 ▸ h2)
  have hW0_lt : W0 < 2 ^ E := by
    have hW0_le_M : W0 ≤ M := by
      have h1 : W0 = 1 * W0 := (Nat.one_mul W0).symm
      have h2 : 1 * W0 ≤ D2 * W0 := Nat.mul_le_mul_right W0 hD2_pos
      exact h1 ▸ h2
    exact Nat.lt_of_le_of_lt hW0_le_M hM_lt_pow2
  have hhe_pos : 1 ≤ heightExp p q r := by
    have hr1 : 1 ≤ r := hr_pos
    cases hr_eq : r with
    | zero => omega
    | succ r' =>
      simp only [heightExp]
      have : 1 ≤ p ^ r' := Nat.pow_pos (by omega)
      omega
  have hpow_lt : 2 ^ (p ^ (r - 1) * (sumA blocks * wordS u)) < 2 ^ (E * heightExp p q r) := by
    have h1 : W0 ^ heightExp p q r < (2 ^ E) ^ heightExp p q r := pow_mul_lt_of_lt hhe_pos hW0_lt
    rw [← Nat.pow_mul] at h1
    exact Nat.lt_of_le_of_lt hH h1
  by_cases hlt' : p ^ (r - 1) * (sumA blocks * wordS u) < E * heightExp p q r
  · exact hlt'
  · exfalso
    exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega)) hpow_lt

/-! ### Theorem 18.3(b): Concrete Stern–Brocot Unbounded-$m$ Exclusions up to $r \le 4,000$ -/

/-- Exact Stern–Brocot Christoffel words along the convergents of `log_2(3)`:
- `sb_1_2 = [true, false]` (`K=1, S=2`, `D = +1`),
- `sb_2_3 = [true, true, false]` (`K=2, S=3`, `D = -1`),
- `sb_3_5 = [true, true, false, true, false]` (`K=3, S=5`, `D = +5`),
- `sb_5_8 = [true, true, false, true, true, false, true, false]` (`K=5, S=8`, `D = +13`),
- `sb_7_11 = sb_2_3 ++ sb_5_8` (`K=7, S=11`, `D = -139`),
- `sb_12_19 = sb_7_11 ++ sb_5_8` (`K=12, S=19`, `D = -7,153`). -/
def sb_1_2 : List Bool := [true, false]
def sb_2_3 : List Bool := [true, true, false]
def sb_3_5 : List Bool := sb_2_3 ++ sb_1_2
def sb_5_8 : List Bool := sb_2_3 ++ sb_3_5
def sb_7_11 : List Bool := sb_2_3 ++ sb_5_8
def sb_12_19 : List Bool := sb_7_11 ++ sb_5_8

theorem isSB_1_1_1_2 : IsSternBrocotPair [true] sb_1_2 :=
  IsSternBrocotPair.left IsSternBrocotPair.root

theorem isSB_2_3_1_2 : IsSternBrocotPair sb_2_3 sb_1_2 :=
  IsSternBrocotPair.right isSB_1_1_1_2

theorem isSB_2_3_3_5 : IsSternBrocotPair sb_2_3 sb_3_5 :=
  IsSternBrocotPair.left isSB_2_3_1_2

theorem isSB_2_3_5_8 : IsSternBrocotPair sb_2_3 sb_5_8 :=
  IsSternBrocotPair.left isSB_2_3_3_5

theorem isSB_7_11_5_8 : IsSternBrocotPair sb_7_11 sb_5_8 :=
  IsSternBrocotPair.right isSB_2_3_5_8

theorem isSB_12_19_5_8 : IsSternBrocotPair sb_12_19 sb_5_8 :=
  IsSternBrocotPair.right isSB_7_11_5_8

/-- **Theorem 18.3(b)(i) (Depth-2 Renormalization — $u = (2,3), v = (1,2)$, ALL $1 \le r \le 187$):**
Under `LMN1995_GeneralBound` + `2^68 ≤ tMin`, NO non-trivial Collatz cycle (of ANY unbounded
ordinary $m$!) can decompose into $1 \le r \le 187$ blocks over `{sb_2_3, sb_1_2}`! -/
theorem theorem_18_3_sb_23_12_le_187
    (hLMN : LMN1995_GeneralBound)
    {tMin S y0 : Nat} {blocks : List (Nat × Nat)}
    (ht68 : 2 ^ 68 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hr_pos : 1 ≤ blocks.length) (hr_le : blocks.length ≤ 187)
    (hS_eq : wordS (blocksWord sb_2_3 sb_1_2 blocks) = S)
    (hchain : IsSBBlockChain sb_2_3 sb_1_2 blocks y0 y0)
    (hy_ge_tMin : ∀ j, j < S → tMin ≤ iter collatzShort j y0)
    (hy0_eq_per : iter collatzShort S y0 = y0)
    (hK_eq : wordK (blocksWord sb_2_3 sb_1_2 blocks) = oddStepsCount S tMin) : False :=
  theorem_18_3_master_renormalized_exclusion hLMN isSB_2_3_1_2
    (by decide) (by decide) (p := 17) (k := 11) (extraBits := 11)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ht68 hcyc hr_pos (by omega) hS_eq hchain hy_ge_tMin hy0_eq_per hK_eq

/-- **Theorem 18.3(b)(ii) (Depth-3 Renormalization — $u = (2,3), v = (3,5)$, ALL $1 \le r \le 170$):**
Under `LMN1995_GeneralBound` + `2^68 ≤ tMin`, NO non-trivial Collatz cycle (of ANY unbounded
ordinary $m$!) can decompose into $1 \le r \le 170$ blocks over `{sb_2_3, sb_3_5}`! -/
theorem theorem_18_3_sb_23_35_le_170
    (hLMN : LMN1995_GeneralBound)
    {tMin S y0 : Nat} {blocks : List (Nat × Nat)}
    (ht68 : 2 ^ 68 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hr_pos : 1 ≤ blocks.length) (hr_le : blocks.length ≤ 170)
    (hS_eq : wordS (blocksWord sb_2_3 sb_3_5 blocks) = S)
    (hchain : IsSBBlockChain sb_2_3 sb_3_5 blocks y0 y0)
    (hy_ge_tMin : ∀ j, j < S → tMin ≤ iter collatzShort j y0)
    (hy0_eq_per : iter collatzShort S y0 = y0)
    (hK_eq : wordK (blocksWord sb_2_3 sb_3_5 blocks) = oddStepsCount S tMin) : False :=
  theorem_18_3_master_renormalized_exclusion hLMN isSB_2_3_3_5
    (by decide) (by decide) (p := 17) (k := 10) (extraBits := 13)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ht68 hcyc hr_pos (by omega) hS_eq hchain hy_ge_tMin hy0_eq_per hK_eq

/-- **Theorem 18.3(b)(iii) (Depth-5 Renormalization — $u = (7,11), v = (5,8)$, ALL $1 \le r \le 990$):**
Under `LMN1995_GeneralBound` + `2^68 ≤ tMin`, NO non-trivial Collatz cycle (of ANY unbounded
ordinary $m$!) can decompose into $1 \le r \le 990$ blocks over `{sb_7_11, sb_5_8}`! -/
theorem theorem_18_3_sb_711_58_le_990
    (hLMN : LMN1995_GeneralBound)
    {tMin S y0 : Nat} {blocks : List (Nat × Nat)}
    (ht68 : 2 ^ 68 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hr_pos : 1 ≤ blocks.length) (hr_le : blocks.length ≤ 990)
    (hS_eq : wordS (blocksWord sb_7_11 sb_5_8 blocks) = S)
    (hchain : IsSBBlockChain sb_7_11 sb_5_8 blocks y0 y0)
    (hy_ge_tMin : ∀ j, j < S → tMin ≤ iter collatzShort j y0)
    (hy0_eq_per : iter collatzShort S y0 = y0)
    (hK_eq : wordK (blocksWord sb_7_11 sb_5_8 blocks) = oddStepsCount S tMin) : False :=
  theorem_18_3_master_renormalized_exclusion hLMN isSB_7_11_5_8
    (by decide) (by decide) (p := 110) (k := 9) (extraBits := 27)
    (by decide) (by decide) (by decide)
    (Nat.le_of_lt pow3_770_lt_pow2_1221)
    four_mul_111_pow_110_lt
    (by decide) (by decide) (by decide) (by decide)
    ht68 hcyc hr_pos (by omega) hS_eq hchain hy_ge_tMin hy0_eq_per hK_eq

/-- **Theorem 18.3(b)(iv) (Depth-6 Renormalization — $u = (12,19), v = (5,8)$, ALL $1 \le r \le 4,000$):**
Under `LMN1995_GeneralBound` + `2^68 ≤ tMin`, NO non-trivial Collatz cycle (of ANY unbounded
ordinary $m$!) can decompose into $1 \le r \le 4,000$ blocks over `{sb_12_19, sb_5_8}`! -/
theorem theorem_18_3_sb_1219_58_le_4000
    (hLMN : LMN1995_GeneralBound)
    {tMin S y0 : Nat} {blocks : List (Nat × Nat)}
    (ht68 : 2 ^ 68 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hr_pos : 1 ≤ blocks.length) (hr_le : blocks.length ≤ 4000)
    (hS_eq : wordS (blocksWord sb_12_19 sb_5_8 blocks) = S)
    (hchain : IsSBBlockChain sb_12_19 sb_5_8 blocks y0 y0)
    (hy_ge_tMin : ∀ j, j < S → tMin ≤ iter collatzShort j y0)
    (hy0_eq_per : iter collatzShort S y0 = y0)
    (hK_eq : wordK (blocksWord sb_12_19 sb_5_8 blocks) = oddStepsCount S tMin) : False :=
  theorem_18_3_master_renormalized_exclusion hLMN isSB_12_19_5_8
    (by decide) (by decide) (p := 500) (k := 8) (extraBits := 37)
    (by decide) (by decide) (by decide)
    (Nat.le_of_lt pow3_6000_lt_pow2_9519)
    four_mul_501_pow_500_lt
    (by decide) (by decide) (by decide) (by decide)
    ht68 hcyc hr_pos (by omega) hS_eq hchain hy_ge_tMin hy0_eq_per hK_eq

end CollatzResearch
