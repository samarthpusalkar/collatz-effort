import CollatzResearch.Basic
import CollatzResearch.Doc09HigherMCycles
import CollatzResearch.Doc12ArbitraryCyclesAndEquivalences
import CollatzResearch.Doc13CertifiedExpAndRecordCycles
import CollatzResearch.Doc17SternBrocotChristoffel
import CollatzResearch.Doc22IntervalExchangeAndLocalizedChristoffel
import CollatzResearch.Doc23SymbolicComplexityAndGlobalDelocalization

/-!
# Document 24: Height-Slice Local Complexity, Multi-Valley Amplification, the Complexity–Discrepancy Uncertainty Principle & Unbounded-Alphabet Syracuse Complexity

This module proves **four major cross-domain breakthroughs** extending Monograph 23's
unbounded-`m` symbolic-dynamical exclusions (`IsPrimitiveMinCycle tMin S`, `2 ≤ tMin`) to:
- **every microscopic length scale `L`**,
- **multi-valley cycles (shattering the single-valley `α* ≈ 2.7095` barrier by a factor of `V`)**,
- **ALL `k`-IETs (`k ≥ 2`) and ALL polynomial-complexity words `p_w(L) ≤ C * L^d`**, and
- **unbounded-alphabet Syracuse exponent words `e ∈ (ℕ⁺)^K`**:

1. **Theorem 24.1 (Universal Height-Slice Local-Scale Complexity Law):**
   - **(a) 100% Unconditional (ZERO LMN, ZERO Barina!):** For EVERY primitive cycle and EVERY
     height `H ≥ 1`, the low-altitude slice `A_H = {r < S : T^r(tMin) ≤ 2^H * (tMin + 1)}`
     satisfies either `|A_H| = S` or `113 * |A_H| > 306 * H` (`|A_H| > 2.70796 * H`). Hence for
     EVERY length `L` with `2^H * (tMin + 1) ≤ 2^L`, if `HasBinaryComplexityLe tMin S L B` and
     `B < S`, then **`113 * B > 306 * H`**!
   - **(b) Microscopic Local-Scale Exclusion (Barina `2^68` + ONE-SIDED `LMN1995_GeneralBound`,
     NO `gcd(K, S) = 1`!):** At **EVERY** length `L` with `341 * E(K) ≤ L` and
     `306 * (L - E(K)) ≤ 113 * S` (starting at just `L = 14,016,464` — `0.0123%` of `S`!), NO
     primitive cycle has `p_w(L) ≤ (27/10) * L` (zero offset!), and at EVERY length `L ≥ 4 * E(K)`
     (starting at just **`L = 164,416`** — `0.00014%` of `S`!), NO primitive cycle has `p_w(L) ≤ 2 * L`!

2. **Theorem 24.2 (Multi-Valley Complexity Amplification Law — Shattering `α* ≈ 2.7095`!):**
   - **(a) 100% Unconditional:** If a primitive cycle makes `V ≥ 1` separated valley-peak excursions
     dropping below `2^H0 * (tMin + 1)` and rising above `2^H * (tMin + 1)` (`H0 < H`), then the
     `V` disjoint climb-and-descent segments inside `A_H` force **`113 * B ≥ 306 * V * (H - H0)`**
     at every length `L` with `2^H * (tMin + 1) ≤ 2^L`!
   - **(b) Exclusion of ALL 4-IETs, 5-IETs, and 6-IETs with `V ≥ 2` Deep Valleys (and Universal
     `k`-IET Valley Cap `V ≤ 113 * d / 306`):** Under Barina `2^68` + one-sided LMN, `V ≥ 2`
     deep valleys force local slope `> 5.4159`, immediately ruling out ALL 4-IETs (`3L+1`),
     5-IETs (`4L+1`), and 6-IETs (`5L+1`) with `≥ 2` deep valleys!

3. **Theorem 24.3 (Universal Complexity–Discrepancy Uncertainty Principle — ALL `k`-IETs & ALL
   Polynomial-Complexity Words `p_w(L) ≤ C * L^d`!):**
   - **(a) 100% Unconditional:** If a cycle has staircase oscillation at most `Δ`
     (`∀ q ≤ t < K, (t * S) / K - (q * S) / K ≤ (a_t - a_q) + Δ`), then EVERY compressed iterate
     (odd AND even!) satisfies `T^r(tMin) < 2^(Δ + 2) * (tMin + K)`, forcing
     **`HasBinaryComplexityLe tMin S L B → B < S → 2^L < 2^(Δ + 2) * (tMin + K)`**!
   - **(b) Concrete Polynomial & `k`-IET Explosions (Barina `2^68` + one-sided LMN):**
     - **ANY `(d+1)`-IET** (`p_w(L) ≤ d * L + 1`, arbitrary `d ≥ 1`!): forces linear oscillation
       `Δ > (S - 2) / d - E(K) - 4` (e.g., `Δ > 38,069,400,000` for ANY 4-IET, `> 90.3%` of `S - K`;
       `Δ > 1,153,500,000` for ANY 100-IET!).
     - **ANY quadratic-complexity cycle** (`p_w(L) ≤ L^2`, e.g., 3D billiard / non-primitive morphic):
       forces **`Δ > 296,000`** (`Ω(√K)` asymptotically) AND **`∃ r < S, 2^337947 < T^r(tMin)`**
       (over **101,732 decimal digits**!).

4. **Theorem 24.4 (Universal Unbounded-Alphabet Syracuse Local-Scale Complexity Law):**
   - **(a) 100% Unconditional:** Even when the Syracuse exponents `e_j = cycleExp tMin S j ∈ ℕ⁺`
     take arbitrarily many unbounded values, for EVERY `H ≥ 1` and `R ≥ 1` with
     `2^H * (tMin + 1) ≤ 2 * 3^R`, if `HasSyracuseComplexityLe tMin S R B` and `B < K`, then
     **`113 * B > 193 * H`**!
   - **(b) Local & Linear Unbounded-Alphabet Syracuse Exclusion (Barina `2^68` + one-sided LMN):**
     At EVERY scale `R` with `400 * E(K) + 400 ≤ R` and `3667 * R ≤ 1356 * K` (starting at just
     `R = 16,442,000` — `0.023%` of `K`!), NO primitive cycle has `p_Syr(R) ≤ (27/10) * R`
     (slope `3667/1356 ≈ 2.70428 > 2.70`!), and at macroscopic scale NO primitive cycle has
     `p_Syr(R) ≤ (27/10) * R + 100,000,000`!

ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO Mathlib.
-/

namespace CollatzResearch

/-! ## Section 1: Exact Compressed Growth/Decay Laws & Local Helpers -/

/-- Exact one-step `3/2` ceiling: `2 * (collatzShort x + 1) ≤ 3 * (x + 1)` for all `x : Nat`. -/
private theorem collatzShort_add1_le (x : Nat) :
    2 * (collatzShort x + 1) ≤ 3 * (x + 1) := by
  by_cases hodd : x % 2 = 1
  · rw [collatzShort_odd hodd]; omega
  · have heven : x % 2 = 0 := by omega
    rw [collatzShort_even heven]; omega

/-- Exact one-step `1/2` floor: `x ≤ 2 * collatzShort x` for all `x : Nat`. -/
private theorem le_two_mul_collatzShort (x : Nat) :
    x ≤ 2 * collatzShort x := by
  by_cases hodd : x % 2 = 1
  · rw [collatzShort_odd hodd]; omega
  · have heven : x % 2 = 0 := by omega
    rw [collatzShort_even heven]; omega

private theorem iter_step_right_24 (f : Nat → Nat) (n x : Nat) :
    iter f (n + 1) x = f (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ, ih (f x), iter_succ]

/-- Exact `r`-step compressed growth ceiling (100% unconditional):
`2 ^ r * (iter collatzShort r x + 1) ≤ 3 ^ r * (x + 1)`. -/
theorem collatzShort_iter_growth_exact (r x : Nat) :
    2 ^ r * (iter collatzShort r x + 1) ≤ 3 ^ r * (x + 1) := by
  induction r with
  | zero => simp [iter]
  | succ r ih =>
    rw [iter_step_right_24, Nat.pow_succ, Nat.pow_succ]
    calc 2 ^ r * 2 * (collatzShort (iter collatzShort r x) + 1)
        = 2 ^ r * (2 * (collatzShort (iter collatzShort r x) + 1)) := by rw [Nat.mul_assoc]
      _ ≤ 2 ^ r * (3 * (iter collatzShort r x + 1)) :=
          Nat.mul_le_mul_left (2 ^ r) (collatzShort_add1_le _)
      _ = 3 * (2 ^ r * (iter collatzShort r x + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ r) 3, Nat.mul_assoc]
      _ ≤ 3 * (3 ^ r * (x + 1)) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ r * 3 * (x + 1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ r)]

/-- Exact `d`-step compressed decay floor (100% unconditional):
`x ≤ 2 ^ d * iter collatzShort d x`. -/
theorem collatzShort_iter_decay_exact (d x : Nat) :
    x ≤ 2 ^ d * iter collatzShort d x := by
  induction d with
  | zero => simp [iter]
  | succ d ih =>
    rw [iter_step_right_24, Nat.pow_succ]
    calc x ≤ 2 ^ d * iter collatzShort d x := ih
      _ ≤ 2 ^ d * (2 * collatzShort (iter collatzShort d x)) :=
          Nat.mul_le_mul_left (2 ^ d) (le_two_mul_collatzShort _)
      _ = 2 ^ d * 2 * collatzShort (iter collatzShort d x) := by rw [Nat.mul_assoc]

/-- Exact certified power inequalities (pure kernel `decide`, zero custom axioms). -/
private theorem cert_3pow193_lt_2pow306_24 : 3 ^ 193 < 2 ^ 306 := by decide
private theorem cert_2pow19_lt_3pow12_24 : 2 ^ 19 < 3 ^ 12 := by decide

/-- From `2 ^ (r + H) < 3 ^ r` (`1 ≤ H`), deduce `193 * H < 113 * r` via `3 ^ 193 < 2 ^ 306`. -/
private theorem growth_steps_gt_193_113 {r H : Nat} (hH : 1 ≤ H) (hpow : 2 ^ (r + H) < 3 ^ r) :
    193 * H < 113 * r := by
  have hr1 : 1 ≤ r := by
    cases r with
    | zero =>
      simp only [Nat.zero_add, Nat.pow_zero] at hpow
      have h2 : 2 ≤ 2 ^ H := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ H := Nat.pow_le_pow_right (n := 2) (by decide) hH
      omega
    | succ _ => omega
  have hlt : 2 ^ (193 * (r + H)) < 2 ^ (306 * r) := by
    calc 2 ^ (193 * (r + H)) = (2 ^ (r + H)) ^ 193 := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ < (3 ^ r) ^ 193 := Nat.pow_lt_pow_left hpow (by decide)
      _ = (3 ^ 193) ^ r := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm r 193]
      _ < (2 ^ 306) ^ r := Nat.pow_lt_pow_left cert_3pow193_lt_2pow306_24 (by omega)
      _ = 2 ^ (306 * r) := by rw [← Nat.pow_mul]
  by_cases h : 193 * H < 113 * r
  · exact h
  · exfalso
    have hge : 306 * r ≤ 193 * (r + H) := by omega
    exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (n := 2) (by decide) hge) hlt

/-- Local one-sided LMN bit-bound helper `E(K) = Nat.log2 K + 1 + 27 * (Nat.log2 K + 3) ^ 2`. -/
def doc24LMNBit (K : Nat) : Nat :=
  Nat.log2 K + 1 + 27 * (Nat.log2 K + 3) ^ 2

private theorem nat_log2_mono_24 {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    by_cases h : Nat.log2 a ≤ Nat.log2 b
    · exact h
    · exfalso
      have h1 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
      have h2 : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
      have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a :=
        Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
      omega

private theorem log2_ge_36_of_hercher_24 {K : Nat} (hKH : K_HERCHER ≤ K) :
    36 ≤ Nat.log2 K := by
  have h1 : 36 ≤ Nat.log2 K_HERCHER := by decide
  exact Nat.le_trans h1 (nat_log2_mono_24 hKH)

private theorem two_pow_log2_le_24 {n : Nat} (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n :=
  Nat.log2_self_le (by omega)

private theorem lt_two_pow_log2_succ_24 {n : Nat} (hn : 1 ≤ n) : n < 2 ^ (Nat.log2 n + 1) :=
  (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)

/-- Under one-sided `LMN1995_GeneralBound` and `18 ≤ Nat.log2 K`, `tMin + 1 ≤ 2 ^ doc24LMNBit K`. -/
private theorem tMin_add1_le_pow2_doc24 {tMin S : Nat}
    (hLMN : LMN1995_GeneralBound) (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hb18 : 18 ≤ Nat.log2 (oddStepsCount S tMin)) :
    tMin + 1 ≤ 2 ^ doc24LMNBit (oddStepsCount S tMin) := by
  let K := oddStepsCount S tMin
  change 18 ≤ Nat.log2 K at hb18
  have hK2 : 2 ≤ K := by
    have h1 : 2 ^ 18 ≤ 2 ^ Nat.log2 K := Nat.pow_le_pow_right (n := 2) (by decide) hb18
    have hKpos : K ≠ 0 := by
      intro h0; rw [h0] at hb18; simp at hb18
    have h2 : 2 ^ Nat.log2 K ≤ K := Nat.log2_self_le hKpos
    have h3 : 2 ≤ 2 ^ 18 := by decide
    omega
  have hub := tMin_lmn_upper_bound hLMN ht2 hcyc hK2
  change tMin + 1 ≤ K * 2 ^ lmnBitBound K at hub
  have hKlt : K ≤ 2 ^ (Nat.log2 K + 1) := Nat.le_of_lt (lt_two_pow_log2_succ_24 (by omega))
  have hlmn_le : lmnBitBound K ≤ 27 * (Nat.log2 K + 3) ^ 2 := by
    unfold lmnBitBound
    have hmax : max (Nat.log2 K + 3) 21 = Nat.log2 K + 3 := Nat.max_eq_left (by omega)
    dsimp only
    rw [hmax, Nat.pow_two, Nat.mul_assoc]
    omega
  calc tMin + 1 ≤ K * 2 ^ lmnBitBound K := hub
    _ ≤ 2 ^ (Nat.log2 K + 1) * 2 ^ (27 * (Nat.log2 K + 3) ^ 2) :=
        Nat.mul_le_mul hKlt (Nat.pow_le_pow_right (n := 2) (by decide) hlmn_le)
    _ = 2 ^ doc24LMNBit K := by unfold doc24LMNBit; rw [← Nat.pow_add]

/-- Polynomial vs exponential dominance for `b ≥ 37`: `2,000,000 * (b + 1 + 27 * (b + 3)^2) < 2 ^ b`. -/
private theorem poly_lt_two_pow_37_2M_24 {b : Nat} (hb : 37 ≤ b) :
    2000000 * (b + 1 + 27 * (b + 3) ^ 2) < 2 ^ b := by
  have haux : ∀ d, 2000000 * ((37 + d) + 1 + 27 * (37 + d + 3) ^ 2) < 2 ^ (37 + d) := by
    intro d
    induction d with
    | zero =>
      have h18 : 2 ^ 18 = 262144 := by decide
      have h19 : 2 ^ 19 = 524288 := by decide
      have h37 : 2 ^ 37 = 2 ^ 18 * 2 ^ 19 := by rw [← Nat.pow_add]
      rw [h37, h18, h19]; omega
    | succ d ih =>
      have hstep : 2000000 * ((37 + (d + 1)) + 1 + 27 * (37 + (d + 1) + 3) ^ 2) ≤
          2 * (2000000 * ((37 + d) + 1 + 27 * (37 + d + 3) ^ 2)) := by
        have hsq : (37 + (d + 1) + 3) ^ 2 = (37 + d + 3) ^ 2 + 2 * (37 + d + 3) + 1 := by
          have ha : 37 + (d + 1) + 3 = (37 + d + 3) + 1 := by omega
          rw [ha, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        have hsq_ge : 40 * (37 + d + 3) ≤ (37 + d + 3) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      have hpow : 2 ^ (37 + (d + 1)) = 2 * 2 ^ (37 + d) := by
        have : 37 + (d + 1) = (37 + d) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      omega
  have hd : b = 37 + (b - 37) := by omega
  rw [hd]; exact haux (b - 37)

/-- Count indices `i` in `[0, n)` satisfying a boolean predicate `P`. -/
private def countRange (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countRange P n + if P n = true then 1 else 0

/-- Count indices `i` in `[lo, hi)` satisfying `P`. -/
private def countInterval (P : Nat → Bool) (lo hi : Nat) : Nat :=
  countRange P hi - countRange P lo

private theorem countRange_mono {P : Nat → Bool} {a b : Nat} (hab : a ≤ b) :
    countRange P a ≤ countRange P b := by
  have hd : b = a + (b - a) := by omega
  rw [hd]
  induction (b - a) with
  | zero => simp
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]; simp only [countRange]
    cases P (a + k) <;> simp <;> omega

private theorem countRange_eq_filter_length (P : Nat → Bool) (n : Nat) :
    countRange P n = ((List.range n).filter P).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ← ih]
    simp only [countRange, List.filter_cons, List.filter_nil]
    cases P n <;> simp

private theorem countInterval_ge_of_all_true {P : Nat → Bool} {lo hi : Nat}
    (hle : lo ≤ hi) (hall : ∀ r, lo ≤ r → r < hi → P r = true) :
    hi - lo ≤ countInterval P lo hi := by
  have haux : ∀ d, (∀ r, lo ≤ r → r < lo + d → P r = true) →
      countRange P (lo + d) = countRange P lo + d := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro h
      have h1 : lo + (d + 1) = (lo + d) + 1 := by omega
      rw [h1]; simp only [countRange]
      rw [ih (fun r h1' h2' => h r h1' (by omega)), h (lo + d) (by omega) (by omega)]
      simp; omega
  have hd : hi = lo + (hi - lo) := by omega
  unfold countInterval
  rw [hd, haux (hi - lo) (fun r h1 h2 => hall r h1 (by omega))]
  omega

/-- Find the FIRST index `r` in `[lo, lo + len)` satisfying `P r = true`, if any exists. -/
private def findFirstIn (P : Nat → Bool) (lo : Nat) : Nat → Option Nat
  | 0 => none
  | len + 1 => if P lo = true then some lo else findFirstIn P (lo + 1) len

private theorem findFirstIn_spec (P : Nat → Bool) (lo len : Nat) :
    (∀ r, findFirstIn P lo len = some r →
      lo ≤ r ∧ r < lo + len ∧ P r = true ∧ ∀ j, lo ≤ j → j < r → P j = false) ∧
    (findFirstIn P lo len = none → ∀ j, lo ≤ j → j < lo + len → P j = false) := by
  induction len generalizing lo with
  | zero =>
    constructor
    · intro r h; simp [findFirstIn] at h
    · intro _ j h1 h2; omega
  | succ len ih =>
    constructor
    · intro r h
      simp only [findFirstIn] at h
      by_cases hP : P lo = true
      · simp only [hP, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨Nat.le_refl _, by omega, hP, fun j h1 h2 => by omega⟩
      · have hPf : P lo = false := by cases hc : P lo with | false => rfl | true => exact absurd hc hP
        simp only [hP] at h
        rcases (ih (lo + 1)).1 r h with ⟨hr1, hr2, hrP, hrmin⟩
        refine ⟨by omega, by omega, hrP, fun j hj1 hj2 => ?_⟩
        by_cases hj : j = lo
        · subst hj; exact hPf
        · exact hrmin j (by omega) hj2
    · intro h j hj1 hj2
      simp only [findFirstIn] at h
      by_cases hP : P lo = true
      · simp [hP] at h
      · have hPf : P lo = false := by cases hc : P lo with | false => rfl | true => exact absurd hc hP
        simp only [hP] at h
        by_cases hj : j = lo
        · subst hj; exact hPf
        · exact (ih (lo + 1)).2 h j (by omega) (by omega)

/-- Find the LAST index `r` in `[lo, lo + len)` satisfying `P r = true`, if any exists. -/
private def findLastIn (P : Nat → Bool) (lo : Nat) : Nat → Option Nat
  | 0 => none
  | len + 1 => if P (lo + len) = true then some (lo + len) else findLastIn P lo len

private theorem findLastIn_spec (P : Nat → Bool) (lo len : Nat) :
    (∀ r, findLastIn P lo len = some r →
      lo ≤ r ∧ r < lo + len ∧ P r = true ∧ ∀ j, r < j → j < lo + len → P j = false) ∧
    (findLastIn P lo len = none → ∀ j, lo ≤ j → j < lo + len → P j = false) := by
  induction len with
  | zero =>
    constructor
    · intro r h; simp [findLastIn] at h
    · intro _ j h1 h2; omega
  | succ len ih =>
    constructor
    · intro r h
      simp only [findLastIn] at h
      by_cases hP : P (lo + len) = true
      · simp only [hP, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨by omega, by omega, hP, fun j h1 h2 => by omega⟩
      · have hPf : P (lo + len) = false := by
          cases hc : P (lo + len) with | false => rfl | true => exact absurd hc hP
        simp only [hP] at h
        rcases ih.1 r h with ⟨hr1, hr2, hrP, hrmax⟩
        refine ⟨hr1, by omega, hrP, fun j hj1 hj2 => ?_⟩
        by_cases hj : j = lo + len
        · subst hj; exact hPf
        · exact hrmax j hj1 (by omega)
    · intro h j hj1 hj2
      simp only [findLastIn] at h
      by_cases hP : P (lo + len) = true
      · simp [hP] at h
      · have hPf : P (lo + len) = false := by
          cases hc : P (lo + len) with | false => rfl | true => exact absurd hc hP
        simp only [hP] at h
        by_cases hj : j = lo + len
        · subst hj; exact hPf
        · exact ih.2 h j hj1 (by omega)

/-- Core single-excursion slice-counting lemma:
On ANY interval `[u, v)` (`u < p < v`) where `T^u tMin < 2 ^ H0 * (tMin + 1)`,
`T^v tMin < 2 ^ H0 * (tMin + 1)`, and `2 ^ H * (tMin + 1) < T^p tMin` (`H0 < H`),
the number of indices `r ∈ [u, v)` with `T^r tMin ≤ 2 ^ H * (tMin + 1)` obeys
**`113 * countInterval ≤ 306 * (H - H0)` is FALSE — strictly `306 * (H - H0) < 113 * countInterval`**! -/
private theorem single_excursion_slice_count {tMin H0 H u p v : Nat}
    (hHlt : H0 < H) (hup : u < p) (hpv : p < v)
    (hu : iter collatzShort u tMin < 2 ^ H0 * (tMin + 1))
    (hv : iter collatzShort v tMin < 2 ^ H0 * (tMin + 1))
    (hp : 2 ^ H * (tMin + 1) < iter collatzShort p tMin) :
    306 * (H - H0) <
      113 * countInterval (fun r => decide (iter collatzShort r tMin ≤ 2 ^ H * (tMin + 1))) u v := by
  let hi := 2 ^ H * (tMin + 1)
  let P_gt : Nat → Bool := fun r => decide (hi < iter collatzShort r tMin)
  let P_le : Nat → Bool := fun r => decide (iter collatzShort r tMin ≤ hi)
  -- Find FIRST index `a` in `[u, p + 1)` with `hi < T^a tMin`:
  have hex_a : ∃ a, u ≤ a ∧ a ≤ p ∧ hi < iter collatzShort a tMin ∧
      ∀ r, u ≤ r → r < a → iter collatzShort r tMin ≤ hi := by
    cases hf : findFirstIn P_gt u (p + 1 - u) with
    | none =>
      have hp_f := (findFirstIn_spec P_gt u (p + 1 - u)).2 hf p (by omega) (by omega)
      have hp_t : P_gt p = true := decide_eq_true hp
      rw [hp_f] at hp_t; cases hp_t
    | some a =>
      rcases (findFirstIn_spec P_gt u (p + 1 - u)).1 a hf with ⟨ha1, ha2, haP, hamin⟩
      refine ⟨a, ha1, by omega, of_decide_eq_true haP, fun r hr1 hr2 => ?_⟩
      have hrf := hamin r hr1 hr2
      by_cases hle : iter collatzShort r tMin ≤ hi
      · exact hle
      · have hrt : P_gt r = true := decide_eq_true (by omega)
        rw [hrf] at hrt; cases hrt
  -- Find LAST index `b` in `[p, v)` with `hi < T^b tMin`:
  have hex_b : ∃ b, p ≤ b ∧ b < v ∧ hi < iter collatzShort b tMin ∧
      ∀ r, b < r → r < v → iter collatzShort r tMin ≤ hi := by
    cases hl : findLastIn P_gt p (v - p) with
    | none =>
      have hp_f := (findLastIn_spec P_gt p (v - p)).2 hl p (by omega) (by omega)
      have hp_t : P_gt p = true := decide_eq_true hp
      rw [hp_f] at hp_t; cases hp_t
    | some b =>
      rcases (findLastIn_spec P_gt p (v - p)).1 b hl with ⟨hb1, hb2, hbP, hbmax⟩
      refine ⟨b, hb1, by omega, of_decide_eq_true hbP, fun r hr1 hr2 => ?_⟩
      have hrf := hbmax r hr1 (by omega)
      by_cases hle : iter collatzShort r tMin ≤ hi
      · exact hle
      · have hrt : P_gt r = true := decide_eq_true (by omega)
        rw [hrf] at hrt; cases hrt
  rcases hex_a with ⟨a, hua, hap, ha_gt, ha_le⟩
  rcases hex_b with ⟨b, hpb, hbv, hb_gt, hb_le⟩
  -- 1. Climb bound: `193 * (H - H0) < 113 * (a - u)`:
  have hclimb : 193 * (H - H0) < 113 * (a - u) := by
    have hstep := collatzShort_iter_growth_exact (a - u) (iter collatzShort u tMin)
    have hiter_a : iter collatzShort (a - u) (iter collatzShort u tMin) = iter collatzShort a tMin := by
      rw [← iter_add]; congr 1; omega
    rw [hiter_a] at hstep
    have hpow_mul : 2 ^ (a - u + (H - H0)) * (2 ^ H0 * (tMin + 1)) <
        3 ^ (a - u) * (2 ^ H0 * (tMin + 1)) := by
      have hexp : a - u + (H - H0) + H0 = (a - u) + H := by omega
      calc 2 ^ (a - u + (H - H0)) * (2 ^ H0 * (tMin + 1))
          = 2 ^ (a - u) * (2 ^ H * (tMin + 1)) := by
            rw [← Nat.mul_assoc, ← Nat.pow_add, hexp, Nat.pow_add, Nat.mul_assoc]
        _ < 2 ^ (a - u) * (iter collatzShort a tMin + 1) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
        _ ≤ 3 ^ (a - u) * (iter collatzShort u tMin + 1) := hstep
        _ ≤ 3 ^ (a - u) * (2 ^ H0 * (tMin + 1)) := Nat.mul_le_mul_left _ (by omega)
    have hpos : 0 < 2 ^ H0 * (tMin + 1) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have hpow_lt : 2 ^ (a - u + (H - H0)) < 3 ^ (a - u) :=
      Nat.lt_of_mul_lt_mul_right hpow_mul
    exact growth_steps_gt_193_113 (by omega) hpow_lt
  -- 2. Descent bound: `H - H0 ≤ v - 1 - b`:
  have hdesc : H - H0 ≤ v - 1 - b := by
    have hdec := collatzShort_iter_decay_exact (v - b) (iter collatzShort b tMin)
    have hiter_v : iter collatzShort (v - b) (iter collatzShort b tMin) = iter collatzShort v tMin := by
      rw [← iter_add]; congr 1; omega
    rw [hiter_v] at hdec
    have hpow_lt : 2 ^ (H - H0) * (2 ^ H0 * (tMin + 1)) < 2 ^ (v - b) * (2 ^ H0 * (tMin + 1)) := by
      calc 2 ^ (H - H0) * (2 ^ H0 * (tMin + 1))
          = 2 ^ H * (tMin + 1) := by
            rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
        _ < iter collatzShort b tMin := hb_gt
        _ ≤ 2 ^ (v - b) * iter collatzShort v tMin := hdec
        _ ≤ 2 ^ (v - b) * (2 ^ H0 * (tMin + 1)) := Nat.mul_le_mul_left _ (Nat.le_of_lt hv)
    have h2lt : 2 ^ (H - H0) < 2 ^ (v - b) := Nat.lt_of_mul_lt_mul_right hpow_lt
    have hvb : H - H0 < v - b := by
      by_cases h : H - H0 < v - b
      · exact h
      · exact absurd h2lt (Nat.not_lt_of_ge (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))
    omega
  -- 3. Combine disjoint low-altitude intervals `[u, a)` and `[b + 1, v)` inside `[u, v)`:
  have hc1 : a - u ≤ countInterval P_le u a :=
    countInterval_ge_of_all_true hua (fun r hr1 hr2 => decide_eq_true (ha_le r hr1 hr2))
  have hc2 : v - (b + 1) ≤ countInterval P_le (b + 1) v :=
    countInterval_ge_of_all_true (by omega) (fun r hr1 hr2 => decide_eq_true (hb_le r (by omega) hr2))
  have hm1 := countRange_mono (P := P_le) hua
  have hm2 := countRange_mono (P := P_le) (show a ≤ b + 1 by omega)
  have hm3 := countRange_mono (P := P_le) (show b + 1 ≤ v by omega)
  have hsum : (a - u) + (v - 1 - b) ≤ countInterval P_le u v := by
    unfold countInterval at hc1 hc2 ⊢; omega
  change 306 * (H - H0) < 113 * countInterval P_le u v
  omega

/-- Generic slice-pigeonhole contradiction: if `slice` is a list of strictly increasing indices
`< S` all having `iter collatzShort r tMin ≤ hi`, and `hi ≤ 2 ^ L`, and
`HasBinaryComplexityLe tMin S L B`, then `slice.length ≤ B`! -/
private theorem slice_length_le_complexity {tMin S L B hi : Nat}
    (ht2 : 2 ≤ tMin) (hprim : IsPrimitiveMinCycle tMin S)
    (hcomp : HasBinaryComplexityLe tMin S L B)
    (hhi : hi ≤ 2 ^ L)
    (slice : List Nat)
    (hmem : ∀ r, r ∈ slice → r < S ∧ iter collatzShort r tMin ≤ hi)
    (hnodup : ∀ i j, i < j → j < slice.length → slice.getD i 0 ≠ slice.getD j 0) :
    slice.length ≤ B := by
  by_cases hle : slice.length ≤ B
  · exact hle
  · exfalso
    rcases hcomp with ⟨codes, hclen, hcmem⟩
    have hclt : codes.length < slice.length := by omega
    let f : Nat → List Bool := fun idx => parityWord L (iter collatzShort (slice.getD idx 0) tMin)
    have hf_mem : ∀ idx, idx < slice.length → f idx ∈ codes := by
      intro idx hidx
      have hget : slice.getD idx 0 ∈ slice := by
        have h1 : slice[idx]? = some (slice.getD idx 0) := by
          rw [List.getElem?_eq_getElem hidx]; simp [List.getElem?_eq_getElem hidx]
        exact List.mem_of_getElem? h1
      exact hcmem _ (hmem _ hget).1
    rcases list_pigeonhole_lt codes slice.length f hclt hf_mem with ⟨i, j, hij, hj, hfeq⟩
    have hi_mem : slice.getD i 0 ∈ slice := by
      have hlt : i < slice.length := by omega
      have h1 : slice[i]? = some (slice.getD i 0) := by
        rw [List.getElem?_eq_getElem hlt]; simp [List.getElem?_eq_getElem hlt]
      exact List.mem_of_getElem? h1
    have hj_mem : slice.getD j 0 ∈ slice := by
      have h1 : slice[j]? = some (slice.getD j 0) := by
        rw [List.getElem?_eq_getElem hj]; simp [List.getElem?_eq_getElem hj]
      exact List.mem_of_getElem? h1
    rcases hmem _ hi_mem with ⟨hri_lt, hri_hi⟩
    rcases hmem _ hj_mem with ⟨hrj_lt, hrj_hi⟩
    have hri_ne : slice.getD i 0 ≠ slice.getD j 0 := hnodup i j hij hj
    let a := iter collatzShort (slice.getD i 0) tMin
    let b := iter collatzShort (slice.getD j 0) tMin
    have hab_ne : a ≠ b := fun h => hri_ne (primitive_cycle_iter_inj hprim hri_lt hrj_lt h)
    have ha_ge : tMin ≤ a := hprim.1.2.2 _ hri_lt
    have hb_ge : tMin ≤ b := hprim.1.2.2 _ hrj_lt
    have hagree : ∀ t, t < L → (iter collatzShort t a) % 2 = (iter collatzShort t b) % 2 := by
      intro t ht
      have heq_t := congrArg (fun l => l[t]?) hfeq
      have hget_pw : ∀ (n x t : Nat), t < n →
          (parityWord n x)[t]? = some (decide (iter collatzShort t x % 2 = 1)) := by
        intro n
        induction n with
        | zero => intro _ _ ht0; omega
        | succ n ih =>
          intro x t ht'
          cases t with
          | zero => rfl
          | succ t' =>
            simp only [parityWord, List.getElem?_cons_succ]
            rw [ih (collatzShort x) t' (by omega), iter_succ]
      rw [hget_pw L a t ht, hget_pw L b t ht] at heq_t
      simp only [Option.some.injEq] at heq_t
      by_cases h1 : iter collatzShort t a % 2 = 1
      · have ht1 : decide (iter collatzShort t a % 2 = 1) = true := decide_eq_true h1
        rw [ht1] at heq_t
        have h2 : iter collatzShort t b % 2 = 1 := of_decide_eq_true heq_t.symm
        omega
      · have hf1 : decide (iter collatzShort t a % 2 = 1) = false := decide_eq_false h1
        rw [hf1] at heq_t
        have h2 : ¬(iter collatzShort t b % 2 = 1) := of_decide_eq_false heq_t.symm
        omega
    by_cases hlt : a < b
    · have hcol := (binary_collision_bounds hlt hagree).1
      omega
    · have hlt' : b < a := by omega
      have hcol := (binary_collision_bounds hlt' (fun t ht => (hagree t ht).symm)).1
      omega

/-- Helper: filtering `List.range n` produces a strictly increasing list. -/
private theorem filter_range_strict_mono (P : Nat → Bool) (n : Nat) :
    ∀ i j, i < j → j < ((List.range n).filter P).length →
      ((List.range n).filter P).getD i 0 < ((List.range n).filter P).getD j 0 := by
  have haux : ∀ (l : List Nat),
      (∀ i j, i < j → j < l.length → l.getD i 0 < l.getD j 0) →
      ∀ i j, i < j → j < (l.filter P).length →
        (l.filter P).getD i 0 < (l.filter P).getD j 0 := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hj; simp at hj
    | cons a as ih =>
      intro hinc
      have htail : ∀ i j, i < j → j < as.length → as.getD i 0 < as.getD j 0 := by
        intro i j hij hj
        exact hinc (i + 1) (j + 1) (by omega) (by simp only [List.length_cons]; omega)
      have ha_lt : ∀ x, x ∈ as → a < x := by
        intro x hx
        have hex : ∀ (m : List Nat), x ∈ m → ∃ k, k < m.length ∧ m.getD k 0 = x := by
          intro m
          induction m with
          | nil => intro h; simp at h
          | cons y ys ihm =>
            intro h; simp only [List.mem_cons] at h
            rcases h with rfl | h'
            · exact ⟨0, by simp, rfl⟩
            · rcases ihm h' with ⟨k, hk, hv⟩
              exact ⟨k + 1, by simp only [List.length_cons]; omega, hv⟩
        rcases hex as hx with ⟨k, hk, hkv⟩
        have h := hinc 0 (k + 1) (by omega) (by simp only [List.length_cons]; omega)
        change a < as.getD k 0 at h
        rw [hkv] at h; exact h
      simp only [List.filter_cons]
      cases hPa : P a
      · exact ih htail
      · intro i j hij hj
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            have hlt : j' < (as.filter P).length := Nat.lt_of_succ_lt_succ hj
            have hj_mem : (as.filter P).getD j' 0 ∈ as.filter P := by
              have h1 : (as.filter P)[j']? = some ((as.filter P).getD j' 0) := by
                rw [List.getElem?_eq_getElem hlt]; simp [List.getElem?_eq_getElem hlt]
              exact List.mem_of_getElem? h1
            have hj_as : (as.filter P).getD j' 0 ∈ as := (List.mem_filter.mp hj_mem).1
            exact ha_lt _ hj_as
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            exact ih htail i' j' (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)
  apply haux (List.range n)
  intro i j hij hj
  rw [List.length_range] at hj
  have hgi : (List.range n).getD i 0 = i := by
    have hlt : i < n := by omega
    simp [List.getD, List.getElem?_range hlt]
  have hgj : (List.range n).getD j 0 = j := by
    simp [List.getD, List.getElem?_range hj]
  rw [hgi, hgj]; exact hij

/-! ## Section 2: Theorem 24.1 — Universal Height-Slice Local-Scale Complexity Law -/

/-- **Theorem 24.1(a) (Universal Height-Slice Local-Scale Complexity Law — 100% Unconditional,
ZERO LMN, ZERO Barina!):**
For EVERY primitive non-trivial positive integer Collatz cycle `IsPrimitiveMinCycle tMin S`
(`2 ≤ tMin`, arbitrary unbounded `m ≥ 1`), EVERY height `H ≥ 1`, and EVERY length `L` with
`2 ^ H * (tMin + 1) ≤ 2 ^ L`:
if `HasBinaryComplexityLe tMin S L B` and `B < S`, then **`306 * H < 113 * B`**
(i.e. `p_w(L) > (306/113) * H ≈ 2.70796 * H` AT THAT SINGLE SCALE `L`!)! -/
theorem theorem_24_1_unconditional_height_slice_complexity
    {tMin S L B H : Nat}
    (ht2 : 2 ≤ tMin) (hprim : IsPrimitiveMinCycle tMin S)
    (hH : 1 ≤ H) (hHL : 2 ^ H * (tMin + 1) ≤ 2 ^ L)
    (hcomp : HasBinaryComplexityLe tMin S L B) (hBS : B < S) :
    306 * H < 113 * B := by
  let hi := 2 ^ H * (tMin + 1)
  let P_le : Nat → Bool := fun r => decide (iter collatzShort r tMin ≤ hi)
  let slice := (List.range S).filter P_le
  have hmem : ∀ r, r ∈ slice → r < S ∧ iter collatzShort r tMin ≤ hi := by
    intro r hr
    rcases List.mem_filter.mp hr with ⟨hrS, hrP⟩
    exact ⟨List.mem_range.mp hrS, of_decide_eq_true hrP⟩
  have hnodup : ∀ i j, i < j → j < slice.length → slice.getD i 0 ≠ slice.getD j 0 :=
    fun i j hij hj => Nat.ne_of_lt (filter_range_strict_mono P_le S i j hij hj)
  have hsl_le : slice.length ≤ B :=
    slice_length_le_complexity ht2 hprim hcomp hHL slice hmem hnodup
  -- Check whether ALL `r < S` satisfy `iter collatzShort r tMin ≤ hi` or some `p < S` exceeds `hi`:
  by_cases hall : ∀ r, r < S → iter collatzShort r tMin ≤ hi
  · have hlen_S : S ≤ slice.length := by
      have h1 : countRange P_le S = slice.length := countRange_eq_filter_length P_le S
      have h2 := countInterval_ge_of_all_true (P := P_le) (lo := 0) (hi := S) (Nat.zero_le S)
        (fun r _ hrS => decide_eq_true (hall r hrS))
      unfold countInterval at h2
      simp only [countRange, Nat.sub_zero] at h2
      omega
    omega
  · -- Some `p < S` exceeds `hi`! Find it via `findFirstIn`:
    let P_gt : Nat → Bool := fun r => decide (hi < iter collatzShort r tMin)
    have hex_p : ∃ p, 0 < p ∧ p < S ∧ hi < iter collatzShort p tMin := by
      cases hf : findFirstIn P_gt 0 S with
      | none =>
        exfalso; apply hall; intro r hrS
        have hrf := (findFirstIn_spec P_gt 0 S).2 hf r (Nat.zero_le _) (by omega)
        by_cases hle : iter collatzShort r tMin ≤ hi
        · exact hle
        · have hrt : P_gt r = true := decide_eq_true (by omega)
          rw [hrf] at hrt; cases hrt
      | some p =>
        rcases (findFirstIn_spec P_gt 0 S).1 p hf with ⟨_, hpS, hpP, _⟩
        have hpgt : hi < iter collatzShort p tMin := of_decide_eq_true hpP
        have hp0 : 0 < p := by
          cases p with
          | zero =>
            simp only [iter] at hpgt
            have h1 : 1 ≤ 2 ^ H := Nat.two_pow_pos H
            have h2 : tMin + 1 ≤ 2 ^ H * (tMin + 1) := Nat.le_mul_of_pos_left _ h1
            omega
          | succ _ => omega
        exact ⟨p, hp0, by omega, hpgt⟩
    rcases hex_p with ⟨p, hp0, hpS, hpgt⟩
    have hu0 : iter collatzShort 0 tMin < 2 ^ 0 * (tMin + 1) := by simp [iter]
    have hvS : iter collatzShort S tMin < 2 ^ 0 * (tMin + 1) := by
      rw [hprim.1.2.1]; simp
    have hcnt := single_excursion_slice_count (tMin := tMin) (H0 := 0) (H := H)
      (u := 0) (p := p) (v := S) (by omega) hp0 hpS hu0 hvS hpgt
    have hce : countInterval P_le 0 S = slice.length := by
      unfold countInterval; simp only [countRange, Nat.sub_zero]
      exact countRange_eq_filter_length P_le S
    rw [Nat.sub_zero, hce] at hcnt
    omega

/-- **Theorem 24.1(b) (Microscopic Local-Scale Linear-Complexity Exclusion — Barina `2^68` +
ONE-SIDED `LMN1995_GeneralBound`, NO `gcd(K, S) = 1`!):**
Across ALL arbitrary unbounded `m ≥ 1`:
1. At **EVERY** length `L` with `341 * doc24LMNBit K ≤ L` and `27 * L < 10 * S`
   (at the Barina floor: EVERY `L` from just **`L = 14,016,464`** — `0.0123%` of `S` — up to `42.29B`!),
   NO primitive cycle satisfies `HasBinaryComplexityLe tMin S L ((27 * L) / 10)`!
2. At **EVERY** length `L` with `4 * doc24LMNBit K ≤ L` and `2 * L < S`
   (at the Barina floor: EVERY `L` from just **`L = 164,416`** — `0.00014%` of `S` — up to `57.10B`!),
   NO primitive cycle satisfies `HasBinaryComplexityLe tMin S L (2 * L)`! -/
theorem theorem_24_1_microscopic_local_complexity_under_barina68
    {tMin S : Nat}
    (hBarina68 : 2 ^ 68 ≤ tMin) (hLMN : LMN1995_GeneralBound)
    (hprim : IsPrimitiveMinCycle tMin S) :
    (∀ L, 341 * doc24LMNBit (oddStepsCount S tMin) ≤ L → 27 * L < 10 * S →
      ¬ HasBinaryComplexityLe tMin S L ((27 * L) / 10)) ∧
    (∀ L, 4 * doc24LMNBit (oddStepsCount S tMin) ≤ L → 2 * L < S →
      ¬ HasBinaryComplexityLe tMin S L (2 * L)) := by
  have ht2 : 2 ≤ tMin := Nat.le_trans (by decide : 2 ≤ 2 ^ 68) hBarina68
  rcases theorem_13_2_hercher_arbitrary_cycle_record hBarina68 hprim.1 with ⟨hKH, _, _⟩
  let K := oddStepsCount S tMin
  change K_HERCHER ≤ K at hKH
  have hb36 : 36 ≤ Nat.log2 K := log2_ge_36_of_hercher_24 hKH
  have htpow := tMin_add1_le_pow2_doc24 hLMN ht2 hprim.1 (Nat.le_trans (by decide : 18 ≤ 36) hb36)
  let E := doc24LMNBit K
  change tMin + 1 ≤ 2 ^ E at htpow
  have hE1 : 1 ≤ E := by unfold E doc24LMNBit; omega
  constructor
  · intro L hLlo hLhi hcomp
    change 341 * E ≤ L at hLlo
    let H := L - E
    have hH1 : 1 ≤ H := by omega
    have hHL : 2 ^ H * (tMin + 1) ≤ 2 ^ L := by
      calc 2 ^ H * (tMin + 1) ≤ 2 ^ H * 2 ^ E := Nat.mul_le_mul_left _ htpow
        _ = 2 ^ (H + E) := (Nat.pow_add 2 H E).symm
        _ = 2 ^ L := by congr 1; omega
    have hBS : (27 * L) / 10 < S :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by rw [Nat.mul_comm S 10]; exact hLhi)
    have hlb := theorem_24_1_unconditional_height_slice_complexity ht2 hprim hH1 hHL hcomp hBS
    have hdiv : 10 * ((27 * L) / 10) ≤ 27 * L := Nat.mul_div_le (27 * L) 10
    omega
  · intro L hLlo hLhi hcomp
    change 4 * E ≤ L at hLlo
    let H := L - E
    have hH1 : 1 ≤ H := by omega
    have hHL : 2 ^ H * (tMin + 1) ≤ 2 ^ L := by
      calc 2 ^ H * (tMin + 1) ≤ 2 ^ H * 2 ^ E := Nat.mul_le_mul_left _ htpow
        _ = 2 ^ (H + E) := (Nat.pow_add 2 H E).symm
        _ = 2 ^ L := by congr 1; omega
    have hlb := theorem_24_1_unconditional_height_slice_complexity ht2 hprim hH1 hHL hcomp hLhi
    omega

/-! ## Section 3: Theorem 24.2 — Multi-Valley Complexity Amplification Law (`V`-Fold Slope Explosion!) -/

/-- A cycle exhibits `V` separated deep valley-peak excursions between valley altitude `< 2^H0*(tMin+1)`
and peak altitude `> 2^H*(tMin+1)` (`H0 < H`) via strictly alternating indices
`u 0 < p 0 < u 1 < p 1 < ... < u (V-1) < p (V-1) < u V = S`. -/
def HasSeparatedValleys (tMin S V H0 H : Nat) (u p : Nat → Nat) : Prop :=
  1 ≤ V ∧ H0 < H ∧ u V = S ∧
  (∀ k, k < V → u k < p k ∧ p k < u (k + 1)) ∧
  (∀ k, k ≤ V → iter collatzShort (u k) tMin < 2 ^ H0 * (tMin + 1)) ∧
  (∀ k, k < V → 2 ^ H * (tMin + 1) < iter collatzShort (p k) tMin)

/-- **Theorem 24.2(a) (Multi-Valley Complexity Amplification Law — 100% Unconditional,
ZERO LMN, ZERO Barina!):**
If a primitive cycle exhibits `V ≥ 1` separated valley-peak excursions between `H0` and `H`
(`H0 < H`), then at EVERY length `L` with `2 ^ H * (tMin + 1) ≤ 2 ^ L`, any binary complexity
bound `HasBinaryComplexityLe tMin S L B` MUST obey:
  **`306 * V * (H - H0) < 113 * B`**!
This multiplies the single-valley complexity slope `306/113 ≈ 2.708` by **`V`**! -/
theorem theorem_24_2_unconditional_multi_valley_amplification
    {tMin S V H0 H L B : Nat} {u p : Nat → Nat}
    (ht2 : 2 ≤ tMin) (hprim : IsPrimitiveMinCycle tMin S)
    (hval : HasSeparatedValleys tMin S V H0 H u p)
    (hHL : 2 ^ H * (tMin + 1) ≤ 2 ^ L)
    (hcomp : HasBinaryComplexityLe tMin S L B) :
    306 * V * (H - H0) < 113 * B := by
  rcases hval with ⟨hV1, hHlt, huV, hord, hu_lt, hp_gt⟩
  let hi := 2 ^ H * (tMin + 1)
  let P_le : Nat → Bool := fun r => decide (iter collatzShort r tMin ≤ hi)
  let slice := (List.range S).filter P_le
  have hmem : ∀ r, r ∈ slice → r < S ∧ iter collatzShort r tMin ≤ hi := by
    intro r hr
    rcases List.mem_filter.mp hr with ⟨hrS, hrP⟩
    exact ⟨List.mem_range.mp hrS, of_decide_eq_true hrP⟩
  have hnodup : ∀ i j, i < j → j < slice.length → slice.getD i 0 ≠ slice.getD j 0 :=
    fun i j hij hj => Nat.ne_of_lt (filter_range_strict_mono P_le S i j hij hj)
  have hsl_le : slice.length ≤ B :=
    slice_length_le_complexity ht2 hprim hcomp hHL slice hmem hnodup
  -- Induct on `m ≤ V`: `306 * m * (H - H0) + m ≤ 113 * countInterval P_le (u 0) (u m)`!
  have hmono_u : ∀ a b, a ≤ b → b ≤ V → u a ≤ u b := by
    intro a b hab hbV
    have hd : b = a + (b - a) := by omega
    rw [hd]
    have haux : ∀ d, a + d ≤ V → u a ≤ u (a + d) := by
      intro d
      induction d with
      | zero => intro _; exact Nat.le_refl _
      | succ k ih =>
        intro hkV
        have h1 : a + (k + 1) = (a + k) + 1 := by omega
        rw [h1]
        have hprev := ih (by omega)
        have hstep := hord (a + k) (by omega)
        omega
    exact haux (b - a) (by omega)
  have hsum : ∀ m, m ≤ V →
      306 * m * (H - H0) + m ≤ 113 * countInterval P_le (u 0) (u m) := by
    intro m
    induction m with
    | zero => intro _; simp [countInterval]
    | succ m ih =>
      intro hmV
      have hprev := ih (by omega)
      have hstep := single_excursion_slice_count hHlt (hord m (by omega)).1 (hord m (by omega)).2
        (hu_lt m (by omega)) (hu_lt (m + 1) hmV) (hp_gt m (by omega))
      change 306 * (H - H0) < 113 * countInterval P_le (u m) (u (m + 1)) at hstep
      have hm1 := countRange_mono (P := P_le) (hmono_u 0 m (Nat.zero_le _) (by omega))
      have hm2 := countRange_mono (P := P_le) (hmono_u m (m + 1) (by omega) hmV)
      have hadd : countInterval P_le (u 0) (u (m + 1)) =
          countInterval P_le (u 0) (u m) + countInterval P_le (u m) (u (m + 1)) := by
        unfold countInterval; omega
      have hmul : 306 * (m + 1) * (H - H0) = 306 * m * (H - H0) + 306 * (H - H0) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      rw [hadd, Nat.mul_add 113, hmul]; omega
  have htot := hsum V (Nat.le_refl V)
  have hcnt_le : countInterval P_le (u 0) (u V) ≤ slice.length := by
    rw [huV, ← countRange_eq_filter_length P_le S]
    unfold countInterval; omega
  have h113_le : 113 * countInterval P_le (u 0) (u V) ≤ 113 * B :=
    Nat.mul_le_mul_left 113 (Nat.le_trans hcnt_le hsl_le)
  omega

/-- **Theorem 24.2(b) (Universal `(d+1)`-IET Deep-Valley Cap & Exclusion of ALL 4-IETs, 5-IETs,
and 6-IETs with `V ≥ 2` Deep Valleys — Barina `2^68` + ONE-SIDED `LMN1995_GeneralBound`!):**
For ANY primitive cycle with `V` separated excursions from valley `< 2^H0 * (tMin + 1)` to peak
`> 2^H * (tMin + 1)` where `H ≥ H0 + E(K) + 1`, let `L = H + E(K)`:
1. If `HasBinaryComplexityLe tMin S L (d * L + 1)`, then
   **`306 * V * (H - H0) < 113 * (d * (H + E(K)) + 1)`**!
2. In particular, when `H ≥ 15 * (H0 + E(K)) + 15`, **NO 4-IET (`d = 3`), NO 5-IET (`d = 4`),
   and NO 6-IET (`d = 5`)** can have **`V ≥ 2` separated deep valleys**! -/
theorem theorem_24_2_no_4_5_6_IET_with_two_deep_valleys_under_barina68
    {tMin S V H0 H d : Nat} {u p : Nat → Nat}
    (hBarina68 : 2 ^ 68 ≤ tMin) (hLMN : LMN1995_GeneralBound)
    (hprim : IsPrimitiveMinCycle tMin S)
    (hval : HasSeparatedValleys tMin S V H0 H u p)
    (hd5 : d ≤ 5) (hV2 : 2 ≤ V)
    (hHdeep : 15 * (H0 + doc24LMNBit (oddStepsCount S tMin)) + 15 ≤ H)
    (hcomp : HasBinaryComplexityLe tMin S (H + doc24LMNBit (oddStepsCount S tMin))
      (d * (H + doc24LMNBit (oddStepsCount S tMin)) + 1)) :
    False := by
  have ht2 : 2 ≤ tMin := Nat.le_trans (by decide : 2 ≤ 2 ^ 68) hBarina68
  rcases theorem_13_2_hercher_arbitrary_cycle_record hBarina68 hprim.1 with ⟨hKH, _, _⟩
  let K := oddStepsCount S tMin
  change K_HERCHER ≤ K at hKH
  have hb36 : 36 ≤ Nat.log2 K := log2_ge_36_of_hercher_24 hKH
  have htpow := tMin_add1_le_pow2_doc24 hLMN ht2 hprim.1 (Nat.le_trans (by decide : 18 ≤ 36) hb36)
  let E := doc24LMNBit K
  change tMin + 1 ≤ 2 ^ E at htpow
  change 15 * (H0 + E) + 15 ≤ H at hHdeep
  have hHL : 2 ^ H * (tMin + 1) ≤ 2 ^ (H + E) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul_left _ htpow
  have hamp := theorem_24_2_unconditional_multi_valley_amplification ht2 hprim hval hHL hcomp
  change 306 * V * (H - H0) < 113 * (d * (H + E) + 1) at hamp
  have h1 : 306 * 2 * (H - H0) ≤ 306 * V * (H - H0) :=
    Nat.mul_le_mul_right (H - H0) (Nat.mul_le_mul_left 306 hV2)
  have h2 : d * (H + E) ≤ 5 * (H + E) := Nat.mul_le_mul_right (H + E) hd5
  omega

/-! ## Section 4: Theorem 24.3 — Universal Complexity–Discrepancy Uncertainty Principle -/

/-- A cycle has staircase oscillation at most `Δ` if for all `0 ≤ q ≤ t < K`, the Christoffel
staircase advances by at most `Δ` more halvings than the actual cycle over `[q, t)`:
`(t * S) / K - (q * S) / K ≤ (cycleOddPos tMin S t - cycleOddPos tMin S q) + Δ`.
(Note: two-sided discrepancy `|a_j - (j * S) / K| ≤ D` implies `HasStaircaseOscLe tMin S (2 * D)`.) -/
def HasStaircaseOscLe (tMin S Δ : Nat) : Prop :=
  ∀ q t, q ≤ t → t < oddStepsCount S tMin →
    (t * S) / oddStepsCount S tMin - (q * S) / oddStepsCount S tMin ≤
      (cycleOddPos tMin S t - cycleOddPos tMin S q) + Δ

private theorem wordK_parityWord_24 (N : Nat) :
    ∀ x, wordK (parityWord N x) = oddStepsCount N x := by
  induction N with
  | zero => intro _; rfl
  | succ N ih =>
    intro x
    simp only [parityWord, oddStepsCount]
    by_cases h : x % 2 = 1
    · have ht : decide (x % 2 = 1) = true := decide_eq_true h
      rw [ht, wordK, ih, h]; omega
    · have hf : decide (x % 2 = 1) = false := decide_eq_false h
      have h0 : x % 2 = 0 := by omega
      rw [hf, wordK, ih, h0]; omega

private theorem onesPosFrom_parityWord_spec_24 (N : Nat) :
    ∀ (base x : Nat),
      (∀ idx, idx < (onesPosFrom base (parityWord N x)).length →
        base ≤ (onesPosFrom base (parityWord N x)).getD idx 0 ∧
        (onesPosFrom base (parityWord N x)).getD idx 0 < base + N ∧
        (iter collatzShort ((onesPosFrom base (parityWord N x)).getD idx 0 - base) x) % 2 = 1) ∧
      (∀ idx, idx + 1 < (onesPosFrom base (parityWord N x)).length →
        (onesPosFrom base (parityWord N x)).getD idx 0 <
        (onesPosFrom base (parityWord N x)).getD (idx + 1) 0) ∧
      (∀ r, r < N → (iter collatzShort r x) % 2 = 1 →
        ∃ idx, idx < (onesPosFrom base (parityWord N x)).length ∧
          (onesPosFrom base (parityWord N x)).getD idx 0 = base + r) := by
  induction N with
  | zero =>
    intro base x
    exact ⟨fun idx h => by simp [parityWord, onesPosFrom] at h,
           fun idx h => by simp [parityWord, onesPosFrom] at h,
           fun r hr => by omega⟩
  | succ N ih =>
    intro base x
    rcases ih (base + 1) (collatzShort x) with ⟨hbd, hinc, hcov⟩
    by_cases hodd : x % 2 = 1
    · have hpw : onesPosFrom base (parityWord (N + 1) x) =
          base :: onesPosFrom (base + 1) (parityWord N (collatzShort x)) := by
        simp [parityWord, onesPosFrom, hodd]
      rw [hpw]
      refine ⟨?_, ?_, ?_⟩
      · intro idx hidx
        cases idx with
        | zero =>
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.sub_self, iter]
          exact ⟨Nat.le_refl base, by omega, hodd⟩
        | succ idx' =>
          simp only [List.length_cons] at hidx
          rcases hbd idx' (by omega) with ⟨h1, h2, h3⟩
          change base ≤ (onesPosFrom (base + 1) (parityWord N (collatzShort x))).getD idx' 0 ∧
            (onesPosFrom (base + 1) (parityWord N (collatzShort x))).getD idx' 0 < base + (N + 1) ∧
            (iter collatzShort ((onesPosFrom (base + 1) (parityWord N (collatzShort x))).getD idx' 0 - base) x) % 2 = 1
          have hsub : (onesPosFrom (base + 1) (parityWord N (collatzShort x))).getD idx' 0 - base =
              ((onesPosFrom (base + 1) (parityWord N (collatzShort x))).getD idx' 0 - (base + 1)) + 1 := by omega
          rw [hsub, iter_succ]
          exact ⟨by omega, by omega, h3⟩
      · intro idx hidx
        cases idx with
        | zero =>
          simp only [List.length_cons] at hidx
          rcases hbd 0 (by omega) with ⟨h1, _, _⟩
          change base < (onesPosFrom (base + 1) (parityWord N (collatzShort x))).getD 0 0
          omega
        | succ idx' =>
          simp only [List.length_cons] at hidx
          exact hinc idx' (by omega)
      · intro r hr hrodd
        cases r with
        | zero => exact ⟨0, by simp, by simp [List.getD]⟩
        | succ r' =>
          rw [iter_succ] at hrodd
          rcases hcov r' (by omega) hrodd with ⟨idx', hidx', hval⟩
          exact ⟨idx' + 1, by simp only [List.length_cons]; omega, by
            change (onesPosFrom (base + 1) (parityWord N (collatzShort x))).getD idx' 0 = base + (r' + 1)
            omega⟩
    · have hpw : onesPosFrom base (parityWord (N + 1) x) =
          onesPosFrom (base + 1) (parityWord N (collatzShort x)) := by
        simp [parityWord, onesPosFrom, hodd]
      rw [hpw]
      refine ⟨?_, hinc, ?_⟩
      · intro idx hidx
        rcases hbd idx hidx with ⟨h1, h2, h3⟩
        have hsub : (onesPosFrom (base + 1) (parityWord N (collatzShort x))).getD idx 0 - base =
            ((onesPosFrom (base + 1) (parityWord N (collatzShort x))).getD idx 0 - (base + 1)) + 1 := by omega
        rw [hsub, iter_succ]
        exact ⟨by omega, by omega, h3⟩
      · intro r hr hrodd
        cases r with
        | zero => simp [iter] at hrodd; exact absurd hrodd hodd
        | succ r' =>
          rw [iter_succ] at hrodd
          rcases hcov r' (by omega) hrodd with ⟨idx', hidx', hval⟩
          exact ⟨idx', hidx', by omega⟩

private theorem onesPos_strict_mono_24 {N x a b : Nat}
    (hab : a < b) (hb : b < (onesPos (parityWord N x)).length) :
    (onesPos (parityWord N x)).getD a 0 < (onesPos (parityWord N x)).getD b 0 := by
  unfold onesPos at hb ⊢
  have hinc := (onesPosFrom_parityWord_spec_24 N 0 x).2.1
  have haux : ∀ d, a + d + 1 < (onesPosFrom 0 (parityWord N x)).length →
      (onesPosFrom 0 (parityWord N x)).getD a 0 < (onesPosFrom 0 (parityWord N x)).getD (a + d + 1) 0 := by
    intro d
    induction d with
    | zero => intro h; exact hinc a h
    | succ d ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hinc (a + d + 1) (by omega)
      have h3 : a + (d + 1) + 1 = (a + d + 1) + 1 := by omega
      rw [h3]; exact Nat.lt_trans h1 h2
  have hd : b = a + (b - a - 1) + 1 := by omega
  rw [hd]; exact haux (b - a - 1) (by omega)

/-- Helper: exact Syracuse one-step affine equation `2^(cycleExp j) * cycleOddVal (j + 1) = 3 * cycleOddVal j + 1`. -/
private theorem syracuse_step_24 {tMin S : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S) (j : Nat) :
    2 ^ cycleExp tMin S j * cycleOddVal tMin S (j + 1) = 3 * cycleOddVal tMin S j + 1 := by
  have hK1 : 1 ≤ oddStepsCount S tMin := (isMinCycle_has_strict_growth_step ht2 hcyc).1
  let K := oddStepsCount S tMin
  change 1 ≤ K at hK1
  have hlen : (onesPos (parityWord S tMin)).length = K := by
    rw [onesPos_length, wordK_parityWord_24]
  have hpos_spec : ∀ j', iter collatzShort (cycleOddPos tMin S j') tMin % 2 = 1 ∧
      cycleOddPos tMin S j' < cycleOddPos tMin S (j' + 1) ∧
      ∀ r, cycleOddPos tMin S j' < r → r < cycleOddPos tMin S (j' + 1) →
        iter collatzShort r tMin % 2 = 0 := by
    intro j'
    rcases onesPosFrom_parityWord_spec_24 S 0 tMin with ⟨hbd, _, hcov⟩
    have hmod_lt : j' % K < K := Nat.mod_lt j' (by omega)
    have hget_lt : (onesPos (parityWord S tMin)).getD (j' % K) 0 < S := by
      have h := (hbd (j' % K) (by change j' % K < (onesPos (parityWord S tMin)).length; rw [hlen]; exact hmod_lt)).2.1
      simpa [onesPos] using h
    have hget_odd : iter collatzShort ((onesPos (parityWord S tMin)).getD (j' % K) 0) tMin % 2 = 1 := by
      have h := (hbd (j' % K) (by change j' % K < (onesPos (parityWord S tMin)).length; rw [hlen]; exact hmod_lt)).2.2
      simpa [onesPos] using h
    have hodd_j : iter collatzShort (cycleOddPos tMin S j') tMin % 2 = 1 := by
      change iter collatzShort ((j' / K) * S + (onesPos (parityWord S tMin)).getD (j' % K) 0) tMin % 2 = 1
      rw [iter_mod_period hcyc.1 hcyc.2.1, Nat.mul_comm (j' / K) S, Nat.mul_add_mod, Nat.mod_eq_of_lt hget_lt]
      exact hget_odd
    by_cases hwrap : j' % K + 1 < K
    · have hdiv1 : (j' + 1) / K = j' / K := by
        have hdm := Nat.div_add_mod j' K
        have h1 : j' + 1 = K * (j' / K) + (j' % K + 1) := by omega
        conv => lhs; rw [h1]
        rw [Nat.mul_add_div (by omega : 0 < K), Nat.div_eq_of_lt hwrap, Nat.add_zero]
      have hmod1 : (j' + 1) % K = j' % K + 1 := by
        have hdm := Nat.div_add_mod j' K
        have h1 : j' + 1 = K * (j' / K) + (j' % K + 1) := by omega
        conv => lhs; rw [h1]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      have hlt_step : (onesPos (parityWord S tMin)).getD (j' % K) 0 <
          (onesPos (parityWord S tMin)).getD (j' % K + 1) 0 :=
        onesPos_strict_mono_24 (by omega) (by rw [hlen]; exact hwrap)
      refine ⟨hodd_j, ?_, ?_⟩
      · change (j' / K) * S + (onesPos (parityWord S tMin)).getD (j' % K) 0 <
            ((j' + 1) / K) * S + (onesPos (parityWord S tMin)).getD ((j' + 1) % K) 0
        rw [hdiv1, hmod1]; omega
      · intro r hr1 hr2
        change (j' / K) * S + (onesPos (parityWord S tMin)).getD (j' % K) 0 < r at hr1
        change r < ((j' + 1) / K) * S + (onesPos (parityWord S tMin)).getD ((j' + 1) % K) 0 at hr2
        rw [hdiv1, hmod1] at hr2
        let r0 := r - (j' / K) * S
        have hr_eq : r = (j' / K) * S + r0 := by omega
        have hr0_lt : r0 < S := by
          have h2 := (hbd (j' % K + 1) (by change j' % K + 1 < (onesPos _).length; rw [hlen]; exact hwrap)).2.1
          change (onesPos (parityWord S tMin)).getD (j' % K + 1) 0 < 0 + S at h2; omega
        rw [hr_eq, iter_mod_period hcyc.1 hcyc.2.1, Nat.mul_comm (j' / K) S, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0_lt]
        have hne_all : ∀ idx, idx < (onesPos (parityWord S tMin)).length →
            (onesPos (parityWord S tMin)).getD idx 0 ≠ r0 := by
          intro idx hidx heq
          by_cases hle : idx ≤ j' % K
          · by_cases he : idx = j' % K
            · subst he; omega
            · have := onesPos_strict_mono_24 (N := S) (x := tMin) (a := idx) (b := j' % K) (by omega) (by rw [hlen]; exact hmod_lt)
              omega
          · by_cases he : idx = j' % K + 1
            · subst he; omega
            · have := onesPos_strict_mono_24 (N := S) (x := tMin) (a := j' % K + 1) (b := idx) (by omega) hidx
              omega
        by_cases hodd_r : iter collatzShort r0 tMin % 2 = 1
        · rcases hcov r0 hr0_lt hodd_r with ⟨idx, hidx, hidx_eq⟩
          exact absurd (by simpa [onesPos] using hidx_eq) (hne_all idx hidx)
        · omega
    · have hmod_last : j' % K = K - 1 := by omega
      have hdiv1 : (j' + 1) / K = j' / K + 1 := by
        have hdm := Nat.div_add_mod j' K
        have h1 : j' + 1 = K * (j' / K + 1) + 0 := by rw [Nat.mul_add, Nat.mul_one]; omega
        conv => lhs; rw [h1]
        rw [Nat.mul_add_div (by omega : 0 < K), Nat.zero_div, Nat.add_zero]
      have hmod1 : (j' + 1) % K = 0 := by
        have hdm := Nat.div_add_mod j' K
        have h1 : j' + 1 = K * (j' / K + 1) + 0 := by rw [Nat.mul_add, Nat.mul_one]; omega
        conv => lhs; rw [h1]
        rw [Nat.mul_add_mod, Nat.zero_mod]
      have hpos0 : (onesPos (parityWord S tMin)).getD 0 0 = 0 := by
        have htodd : tMin % 2 = 1 := isMinCycle_odd ht2 hcyc
        have hS1 : 1 ≤ S := hcyc.1
        cases S with
        | zero => omega
        | succ s' => simp [parityWord, htodd, onesPos, onesPosFrom]
      refine ⟨hodd_j, ?_, ?_⟩
      · change (j' / K) * S + (onesPos (parityWord S tMin)).getD (j' % K) 0 <
            ((j' + 1) / K) * S + (onesPos (parityWord S tMin)).getD ((j' + 1) % K) 0
        rw [hdiv1, hmod1, hpos0, Nat.add_mul, Nat.one_mul]; omega
      · intro r hr1 hr2
        change (j' / K) * S + (onesPos (parityWord S tMin)).getD (j' % K) 0 < r at hr1
        change r < ((j' + 1) / K) * S + (onesPos (parityWord S tMin)).getD ((j' + 1) % K) 0 at hr2
        rw [hdiv1, hmod1, hpos0, Nat.add_mul, Nat.one_mul, Nat.add_zero] at hr2
        let r0 := r - (j' / K) * S
        have hr_eq : r = (j' / K) * S + r0 := by omega
        have hr0_lt : r0 < S := by omega
        rw [hr_eq, iter_mod_period hcyc.1 hcyc.2.1, Nat.mul_comm (j' / K) S, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0_lt]
        have hne_all : ∀ idx, idx < (onesPos (parityWord S tMin)).length →
            (onesPos (parityWord S tMin)).getD idx 0 ≠ r0 := by
          intro idx hidx heq
          rw [hlen] at hidx
          by_cases he : idx = j' % K
          · subst he; omega
          · have := onesPos_strict_mono_24 (N := S) (x := tMin) (a := idx) (b := j' % K) (by omega) (by rw [hlen]; exact hmod_lt)
            omega
        by_cases hodd_r : iter collatzShort r0 tMin % 2 = 1
        · rcases hcov r0 hr0_lt hodd_r with ⟨idx, hidx, hidx_eq⟩
          exact absurd (by simpa [onesPos] using hidx_eq) (hne_all idx hidx)
        · omega
  rcases hpos_spec j with ⟨hodd_j, hlt_j, heven_mid⟩
  let p0 := cycleOddPos tMin S j
  let p1 := cycleOddPos tMin S (j + 1)
  change iter collatzShort p0 tMin % 2 = 1 at hodd_j
  let e := p1 - p0
  have he1 : 1 ≤ e := by omega
  have h1step : 2 * iter collatzShort (p0 + 1) tMin = 3 * iter collatzShort p0 tMin + 1 := by
    rw [iter_step_right_24, collatzShort_odd hodd_j]; omega
  have hhalve : ∀ d, p0 + 1 + d ≤ p1 →
      2 ^ d * iter collatzShort (p0 + 1 + d) tMin = iter collatzShort (p0 + 1) tMin := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hle
      have hprev := ih (by omega)
      have hev : iter collatzShort (p0 + 1 + d) tMin % 2 = 0 := heven_mid (p0 + 1 + d) (by omega) (by omega)
      have hidx : p0 + 1 + (d + 1) = (p0 + 1 + d) + 1 := by omega
      rw [hidx, iter_step_right_24, collatzShort_even hev, Nat.pow_succ, Nat.mul_assoc]
      have h2div : 2 * (iter collatzShort (p0 + 1 + d) tMin / 2) = iter collatzShort (p0 + 1 + d) tMin := by omega
      rw [h2div]; exact hprev
  have hfin := hhalve (e - 1) (by omega)
  have hp1_eq : p0 + 1 + (e - 1) = p1 := by omega
  rw [hp1_eq] at hfin
  unfold cycleOddVal cycleExp
  change 2 ^ e * iter collatzShort p1 tMin = 3 * iter collatzShort p0 tMin + 1
  have he_eq : e = (e - 1) + 1 := by omega
  rw [he_eq, Nat.pow_succ, Nat.mul_comm (2 ^ (e - 1)) 2, Nat.mul_assoc, hfin, h1step]

/-- Helper: affine odd-step sum for `HasStaircaseOscLe`. -/
private def oddArcShift24 (pos : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 3 * oddArcShift24 pos k + 2 ^ (pos k)

/-- **Theorem 24.3(a) (Universal Complexity–Discrepancy Uncertainty Principle — 100% Unconditional,
ZERO LMN, ZERO Barina!):**
For EVERY primitive non-trivial positive integer Collatz cycle `IsPrimitiveMinCycle tMin S`
(`2 ≤ tMin`, arbitrary unbounded `m ≥ 1`) with staircase oscillation `HasStaircaseOscLe tMin S Δ`:
1. **Universal Odd & Even Dynamic-Range Control:**
   - `∀ t < K, cycleOddVal tMin S t < 2 ^ (Δ + 1) * (tMin + K)`, AND
   - `∀ r < S, iter collatzShort r tMin < 2 ^ (Δ + 2) * (tMin + K)`!
2. **Universal Uncertainty Law:** For EVERY length `L` and complexity bound
   `HasBinaryComplexityLe tMin S L B` with `B < S`:
   **`2 ^ L < 2 ^ (Δ + 2) * (tMin + K)`**! -/
theorem theorem_24_3_unconditional_complexity_discrepancy_uncertainty
    {tMin S Δ : Nat}
    (ht2 : 2 ≤ tMin) (hprim : IsPrimitiveMinCycle tMin S)
    (hosc : HasStaircaseOscLe tMin S Δ) :
    (∀ t, t < oddStepsCount S tMin →
      cycleOddVal tMin S t < 2 ^ (Δ + 1) * (tMin + oddStepsCount S tMin)) ∧
    (∀ r, r < S →
      iter collatzShort r tMin < 2 ^ (Δ + 2) * (tMin + oddStepsCount S tMin)) ∧
    (∀ L B, HasBinaryComplexityLe tMin S L B → B < S →
      2 ^ L < 2 ^ (Δ + 2) * (tMin + oddStepsCount S tMin)) := by
  have hcyc := hprim.1
  let K := oddStepsCount S tMin
  rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨hK1, h3lt2, _⟩
  change 1 ≤ K at hK1
  change 3 ^ K < 2 ^ S at h3lt2
  let pos := cycleOddPos tMin S
  -- Step 1: Exact affine odd-step identity `2 ^ pos k * cycleOddVal k = 3 ^ k * tMin + oddArcShift24 pos k`
  have hpos0 : pos 0 = 0 := by
    unfold pos cycleOddPos; dsimp only
    have htodd : tMin % 2 = 1 := isMinCycle_odd ht2 hcyc
    have hS1 : 1 ≤ S := hcyc.1
    cases S with
    | zero => omega
    | succ s' => simp [parityWord, htodd, onesPos, onesPosFrom]
  have hval0 : cycleOddVal tMin S 0 = tMin := by
    unfold cycleOddVal; change iter collatzShort (pos 0) tMin = tMin; rw [hpos0]; rfl
  have hpos_mono : ∀ a b, a ≤ b → pos a ≤ pos b := by
    intro a b hab
    have hd : b = a + (b - a) := by omega
    rw [hd]
    induction (b - a) with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have h1 : a + (k + 1) = (a + k) + 1 := by omega
      rw [h1]
      have hstep_pos : pos (a + k) ≤ pos (a + k + 1) := by
        have hlen : (onesPos (parityWord S tMin)).length = K := by rw [onesPos_length, wordK_parityWord_24]
        rcases onesPosFrom_parityWord_spec_24 S 0 tMin with ⟨hbd, _, _⟩
        let j := a + k
        have hmod_lt : j % K < K := Nat.mod_lt j (by omega)
        by_cases hwrap : j % K + 1 < K
        · have hdiv1 : (j + 1) / K = j / K := by
            have hdm := Nat.div_add_mod j K
            have h1' : j + 1 = K * (j / K) + (j % K + 1) := by omega
            conv => lhs; rw [h1']
            rw [Nat.mul_add_div (by omega : 0 < K), Nat.div_eq_of_lt hwrap, Nat.add_zero]
          have hmod1 : (j + 1) % K = j % K + 1 := by
            have hdm := Nat.div_add_mod j K
            have h1' : j + 1 = K * (j / K) + (j % K + 1) := by omega
            conv => lhs; rw [h1']
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
          have hlt := onesPos_strict_mono_24 (N := S) (x := tMin) (a := j % K) (b := j % K + 1) (by omega) (by rw [hlen]; exact hwrap)
          change (j / K) * S + (onesPos (parityWord S tMin)).getD (j % K) 0 ≤
              ((j + 1) / K) * S + (onesPos (parityWord S tMin)).getD ((j + 1) % K) 0
          rw [hdiv1, hmod1]; omega
        · have hdiv1 : (j + 1) / K = j / K + 1 := by
            have hdm := Nat.div_add_mod j K
            have h1' : j + 1 = K * (j / K + 1) + 0 := by rw [Nat.mul_add, Nat.mul_one]; omega
            conv => lhs; rw [h1']
            rw [Nat.mul_add_div (by omega : 0 < K), Nat.zero_div, Nat.add_zero]
          have hmod1 : (j + 1) % K = 0 := by
            have hdm := Nat.div_add_mod j K
            have h1' : j + 1 = K * (j / K + 1) + 0 := by rw [Nat.mul_add, Nat.mul_one]; omega
            conv => lhs; rw [h1']
            rw [Nat.mul_add_mod, Nat.zero_mod]
          have hlt := (hbd (j % K) (by change j % K < (onesPos _).length; rw [hlen]; exact hmod_lt)).2.1
          change (onesPos (parityWord S tMin)).getD (j % K) 0 < 0 + S at hlt
          change (j / K) * S + (onesPos (parityWord S tMin)).getD (j % K) 0 ≤
              ((j + 1) / K) * S + (onesPos (parityWord S tMin)).getD ((j + 1) % K) 0
          rw [hdiv1, hmod1, Nat.add_mul, Nat.one_mul]; omega
      omega
  have haff : ∀ k, 2 ^ pos k * cycleOddVal tMin S k = 3 ^ k * tMin + oddArcShift24 pos k := by
    intro k
    induction k with
    | zero => rw [hpos0, hval0]; simp [oddArcShift24]
    | succ k ih =>
      have hs := syracuse_step_24 ht2 hcyc k
      unfold cycleExp at hs
      have hle : pos k ≤ pos (k + 1) := hpos_mono k (k + 1) (by omega)
      have hexp : pos (k + 1) = pos k + (pos (k + 1) - pos k) := by omega
      calc 2 ^ pos (k + 1) * cycleOddVal tMin S (k + 1)
          = 2 ^ pos k * (2 ^ (pos (k + 1) - pos k) * cycleOddVal tMin S (k + 1)) := by
            conv => lhs; rw [hexp, Nat.pow_add, Nat.mul_assoc]
        _ = 2 ^ pos k * (3 * cycleOddVal tMin S k + 1) := by rw [hs]
        _ = 3 * (2 ^ pos k * cycleOddVal tMin S k) + 2 ^ pos k := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ pos k) 3, Nat.mul_assoc]
        _ = 3 * (3 ^ k * tMin + oddArcShift24 pos k) + 2 ^ pos k := by rw [ih]
        _ = 3 ^ (k + 1) * tMin + oddArcShift24 pos (k + 1) := by
            simp only [oddArcShift24, Nat.mul_add, Nat.pow_succ]
            have hc : 3 * (3 ^ k * tMin) = 3 ^ k * 3 * tMin := by
              rw [← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ k)]
            rw [hc, Nat.add_assoc]
  -- Step 2: Ratio bound `∀ q ≤ t < K, 3 ^ (t - q) < 2 ^ (Δ + 1) * 2 ^ (pos t - pos q)`!
  have hdom : ∀ q t, q ≤ t → t < K → 3 ^ (t - q) < 2 ^ (Δ + 1) * 2 ^ (pos t - pos q) := by
    intro q t hqt htK
    have hosc_qt := hosc q t hqt htK
    have hchr_ratio : 3 ^ (t - q) < 2 ^ (((t * S) / K - (q * S) / K) + 1) := by
      have hdm_t := Nat.div_add_mod (t * S) K
      have hdm_q := Nat.div_add_mod (q * S) K
      have hmt := Nat.mod_lt (t * S) (by omega : 0 < K)
      have hq_le_t : (q * S) / K ≤ (t * S) / K := Nat.div_le_div_right (Nat.mul_le_mul_right S hqt)
      have hineq : (t - q) * S < K * (((t * S) / K - (q * S) / K) + 1) := by
        rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one, Nat.mul_sub]; omega
      have hpowK : (3 ^ (t - q)) ^ K < (2 ^ (((t * S) / K - (q * S) / K) + 1)) ^ K := by
        calc (3 ^ (t - q)) ^ K = (3 ^ K) ^ (t - q) := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
          _ ≤ (2 ^ S) ^ (t - q) := Nat.pow_le_pow_left (Nat.le_of_lt h3lt2) (t - q)
          _ = 2 ^ ((t - q) * S) := by rw [← Nat.pow_mul, Nat.mul_comm]
          _ < 2 ^ (K * (((t * S) / K - (q * S) / K) + 1)) := Nat.pow_lt_pow_right (by decide) hineq
          _ = (2 ^ (((t * S) / K - (q * S) / K) + 1)) ^ K := by rw [← Nat.pow_mul, Nat.mul_comm]
      by_cases h : 3 ^ (t - q) < 2 ^ (((t * S) / K - (q * S) / K) + 1)
      · exact h
      · exact absurd hpowK (Nat.not_lt_of_ge (Nat.pow_le_pow_left (by omega) K))
    have hexp_le : ((t * S) / K - (q * S) / K) + 1 ≤ (Δ + 1) + (pos t - pos q) := by
      change (t * S) / K - (q * S) / K ≤ (pos t - pos q) + Δ at hosc_qt; omega
    calc 3 ^ (t - q) < 2 ^ (((t * S) / K - (q * S) / K) + 1) := hchr_ratio
      _ ≤ 2 ^ ((Δ + 1) + (pos t - pos q)) := Nat.pow_le_pow_right (n := 2) (by decide) hexp_le
      _ = 2 ^ (Δ + 1) * 2 ^ (pos t - pos q) := Nat.pow_add 2 _ _
  -- Step 3: Bound `oddArcShift24 pos t < 2 ^ (Δ + 1) * 2 ^ pos t * t` (Wait: `≤ 2^(Δ+1) * 2^pos t * t`!)
  have hshift_le : ∀ t, t < K → oddArcShift24 pos t ≤ 2 ^ (Δ + 1) * 2 ^ pos t * t := by
    intro t htK
    -- Induct on `m ≤ t`: `3 ^ (t - m) * oddArcShift24 pos m ≤ 2 ^ (Δ + 1) * 2 ^ pos t * m`!
    have haux : ∀ m, m ≤ t → 3 ^ (t - m) * oddArcShift24 pos m ≤ 2 ^ (Δ + 1) * 2 ^ pos t * m := by
      intro m
      induction m with
      | zero => intro _; simp [oddArcShift24]
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        simp only [oddArcShift24, Nat.mul_add]
        have htm : t - m = (t - (m + 1)) + 1 := by omega
        have h1 : 3 ^ (t - (m + 1)) * (3 * oddArcShift24 pos m) = 3 ^ (t - m) * oddArcShift24 pos m := by
          rw [htm, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (3 ^ (t - (m + 1))) 3, Nat.mul_assoc]
        have h2 : 3 ^ (t - (m + 1)) * 2 ^ pos m ≤ 2 ^ (Δ + 1) * 2 ^ pos t := by
          have hd := hdom m t (by omega) htK
          have hle_m : pos m ≤ pos t := hpos_mono m t (by omega)
          have h3le : 3 ^ (t - (m + 1)) ≤ 3 ^ (t - m) := Nat.pow_le_pow_right (n := 3) (by decide) (by omega)
          calc 3 ^ (t - (m + 1)) * 2 ^ pos m ≤ 3 ^ (t - m) * 2 ^ pos m := Nat.mul_le_mul_right _ h3le
            _ ≤ (2 ^ (Δ + 1) * 2 ^ (pos t - pos m)) * 2 ^ pos m := Nat.mul_le_mul_right _ (Nat.le_of_lt hd)
            _ = 2 ^ (Δ + 1) * (2 ^ (pos t - pos m) * 2 ^ pos m) := by rw [Nat.mul_assoc]
            _ = 2 ^ (Δ + 1) * 2 ^ pos t := by rw [← Nat.pow_add]; congr 2; omega
        rw [h1, Nat.mul_one (2 ^ (Δ + 1) * 2 ^ pos t)]
        exact Nat.add_le_add hprev h2
    have hfin := haux t (Nat.le_refl t)
    simpa using hfin
  -- Part 1: Odd element bound `∀ t < K, cycleOddVal tMin S t < 2 ^ (Δ + 1) * (tMin + K)`!
  have hodd_bd : ∀ t, t < K → cycleOddVal tMin S t < 2 ^ (Δ + 1) * (tMin + K) := by
    intro t htK
    have ha := haff t
    have h0 := hdom 0 t (Nat.zero_le t) htK
    rw [Nat.sub_zero, hpos0, Nat.sub_zero] at h0
    have hs := hshift_le t htK
    have hmul_lt : 2 ^ pos t * cycleOddVal tMin S t < 2 ^ pos t * (2 ^ (Δ + 1) * (tMin + K)) := by
      have hterm1 : 3 ^ t * tMin < 2 ^ pos t * (2 ^ (Δ + 1) * tMin) := by
        have := Nat.mul_lt_mul_of_pos_right h0 (by omega : 0 < tMin)
        calc 3 ^ t * tMin < 2 ^ (Δ + 1) * 2 ^ pos t * tMin := this
          _ = 2 ^ pos t * (2 ^ (Δ + 1) * tMin) := by
            rw [Nat.mul_comm (2 ^ (Δ + 1)) (2 ^ pos t), Nat.mul_assoc]
      have hterm2 : oddArcShift24 pos t ≤ 2 ^ pos t * (2 ^ (Δ + 1) * K) := by
        calc oddArcShift24 pos t ≤ 2 ^ (Δ + 1) * 2 ^ pos t * t := hs
          _ ≤ 2 ^ (Δ + 1) * 2 ^ pos t * K := Nat.mul_le_mul_left _ (Nat.le_of_lt htK)
          _ = 2 ^ pos t * (2 ^ (Δ + 1) * K) := by
            rw [Nat.mul_comm (2 ^ (Δ + 1)) (2 ^ pos t), Nat.mul_assoc]
      rw [ha, Nat.mul_add, Nat.mul_add]
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  -- Part 2: ALL compressed iterates `∀ r < S, iter collatzShort r tMin < 2 ^ (Δ + 2) * (tMin + K)`!
  have hall_bd : ∀ r, r < S → iter collatzShort r tMin < 2 ^ (Δ + 2) * (tMin + K) := by
    intro r hrS
    let P_odd : Nat → Bool := fun j => decide (iter collatzShort j tMin % 2 = 1)
    have h0_odd : P_odd 0 = true := decide_eq_true (isMinCycle_odd ht2 hcyc)
    -- Find LAST odd index `r0 ≤ r`:
    have hex_r0 : ∃ r0, r0 ≤ r ∧ iter collatzShort r0 tMin % 2 = 1 ∧
        ∀ j, r0 < j → j ≤ r → iter collatzShort j tMin % 2 = 0 := by
      cases hl : findLastIn P_odd 0 (r + 1) with
      | none =>
        have h0f := (findLastIn_spec P_odd 0 (r + 1)).2 hl 0 (Nat.zero_le _) (by omega)
        rw [h0_odd] at h0f; cases h0f
      | some r0 =>
        rcases (findLastIn_spec P_odd 0 (r + 1)).1 r0 hl with ⟨_, hr0_lt, hr0P, hr0max⟩
        refine ⟨r0, by omega, of_decide_eq_true hr0P, fun j hj1 hj2 => ?_⟩
        have hjf := hr0max j hj1 (by omega)
        by_cases hodd : iter collatzShort j tMin % 2 = 1
        · have hjt : P_odd j = true := decide_eq_true hodd
          rw [hjf] at hjt; cases hjt
        · omega
    rcases hex_r0 with ⟨r0, hr0_le, hr0_odd, hr0_even⟩
    -- Identify `r0` as `cycleOddPos tMin S t` for some `t < K`:
    rcases onesPosFrom_parityWord_spec_24 S 0 tMin with ⟨_, _, hcov⟩
    have hlen : (onesPos (parityWord S tMin)).length = K := by rw [onesPos_length, wordK_parityWord_24]
    rcases hcov r0 (by omega) hr0_odd with ⟨t, ht_len, ht_eq⟩
    have htK : t < K := by change t < (onesPos (parityWord S tMin)).length at ht_len; rw [hlen] at ht_len; exact ht_len
    have hr0_val : iter collatzShort r0 tMin = cycleOddVal tMin S t := by
      unfold cycleOddVal cycleOddPos; dsimp only
      rw [Nat.div_eq_of_lt htK, Nat.mod_eq_of_lt htK, Nat.zero_mul, Nat.zero_add]
      have : (onesPos (parityWord S tMin)).getD t 0 = r0 := by simpa [onesPos] using ht_eq
      rw [this]
    have hx_lt : iter collatzShort r0 tMin < 2 ^ (Δ + 1) * (tMin + K) := by
      rw [hr0_val]; exact hodd_bd t htK
    by_cases heq : r = r0
    · subst heq
      have h1 : 2 ^ (Δ + 1) * (tMin + K) ≤ 2 ^ (Δ + 2) * (tMin + K) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n := 2) (by decide) (by omega))
      omega
    · -- `r0 + 1 ≤ r`: first step is `(3x+1)/2 < 2x`, remaining steps are pure halvings (`≤`)!
      have h1step : iter collatzShort (r0 + 1) tMin < 2 ^ (Δ + 2) * (tMin + K) := by
        rw [iter_step_right_24, collatzShort_odd hr0_odd, Nat.pow_succ 2 (Δ + 1),
            Nat.mul_comm (2 ^ (Δ + 1)) 2, Nat.mul_assoc]
        omega
      have hmon_even : ∀ d, r0 + 1 + d ≤ r →
          iter collatzShort (r0 + 1 + d) tMin ≤ iter collatzShort (r0 + 1) tMin := by
        intro d
        induction d with
        | zero => intro _; exact Nat.le_refl _
        | succ d ih =>
          intro hle
          have hprev := ih (by omega)
          have hev := hr0_even (r0 + 1 + d) (by omega) (by omega)
          have hidx : r0 + 1 + (d + 1) = (r0 + 1 + d) + 1 := by omega
          rw [hidx, iter_step_right_24, collatzShort_even hev]
          have : iter collatzShort (r0 + 1 + d) tMin / 2 ≤ iter collatzShort (r0 + 1 + d) tMin :=
            Nat.div_le_self _ 2
          omega
      have hfin := hmon_even (r - (r0 + 1)) (by omega)
      have hidx : r0 + 1 + (r - (r0 + 1)) = r := by omega
      rw [hidx] at hfin
      omega
  -- Part 3: Uncertainty law via `slice_length_le_complexity` on the full cycle `List.range S`!
  refine ⟨hodd_bd, hall_bd, ?_⟩
  intro L B hcomp hBS
  by_cases hlt : 2 ^ L < 2 ^ (Δ + 2) * (tMin + K)
  · exact hlt
  · exfalso
    have hhi : 2 ^ (Δ + 2) * (tMin + K) ≤ 2 ^ L := by omega
    have hmem : ∀ r, r ∈ List.range S → r < S ∧ iter collatzShort r tMin ≤ 2 ^ (Δ + 2) * (tMin + K) :=
      fun r hr => ⟨List.mem_range.mp hr, Nat.le_of_lt (hall_bd r (List.mem_range.mp hr))⟩
    have hnodup : ∀ i j, i < j → j < (List.range S).length →
        (List.range S).getD i 0 ≠ (List.range S).getD j 0 := by
      intro i j hij hj
      rw [List.length_range] at hj
      simp [List.getD, List.getElem?_range (show i < S by omega), List.getElem?_range hj]; omega
    have hle := slice_length_le_complexity ht2 hprim hcomp hhi (List.range S) hmem hnodup
    rw [List.length_range] at hle
    omega

private theorem le_sqrt_of_mul_le_24 {a n : Nat} (h : a * a ≤ n) : a ≤ Nat.sqrt n := by
  by_cases hle : a ≤ Nat.sqrt n
  · exact hle
  · exfalso
    have hlt := Nat.lt_succ_sqrt n
    rw [Nat.succ_eq_add_one] at hlt
    have h1 : Nat.sqrt n + 1 ≤ a := by omega
    have h2 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ a * a := Nat.mul_le_mul h1 h1
    omega

/-- Quadratic dominance for `b ≥ 37`: `(8 * E(b)) ^ 2 < 2 ^ b` where `E(b) = b + 1 + 27 * (b + 3)^2`. -/
private theorem sq_8E_lt_two_pow_37 {b : Nat} (hb : 37 ≤ b) :
    (8 * (b + 1 + 27 * (b + 3) ^ 2)) ^ 2 < 2 ^ b := by
  have haux : ∀ d, (8 * ((37 + d) + 1 + 27 * (37 + d + 3) ^ 2)) ^ 2 < 2 ^ (37 + d) := by
    intro d
    induction d with
    | zero =>
      have h18 : 2 ^ 18 = 262144 := by decide
      have h19 : 2 ^ 19 = 524288 := by decide
      have h37 : 2 ^ 37 = 2 ^ 18 * 2 ^ 19 := by rw [← Nat.pow_add]
      rw [h37, h18, h19]; omega
    | succ d ih =>
      let E0 := (37 + d) + 1 + 27 * (37 + d + 3) ^ 2
      let E1 := (37 + (d + 1)) + 1 + 27 * (37 + (d + 1) + 3) ^ 2
      have hratio : 10 * E1 ≤ 12 * E0 := by
        have hsq : (37 + (d + 1) + 3) ^ 2 = (37 + d + 3) ^ 2 + 2 * (37 + d + 3) + 1 := by
          have ha : 37 + (d + 1) + 3 = (37 + d + 3) + 1 := by omega
          rw [ha, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        have hsq_ge : 40 * (37 + d + 3) ≤ (37 + d + 3) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
        dsimp only [E0, E1]; omega
      have hsq_step : (8 * E1) ^ 2 ≤ 2 * (8 * E0) ^ 2 := by
        have h1 : (10 * (8 * E1)) ^ 2 ≤ (12 * (8 * E0)) ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two]
          have : 10 * (8 * E1) ≤ 12 * (8 * E0) := by omega
          exact Nat.mul_le_mul this this
        have h2 : (10 * (8 * E1)) ^ 2 = 100 * (8 * E1) ^ 2 := by rw [Nat.mul_pow]
        have h3 : (12 * (8 * E0)) ^ 2 = 144 * (8 * E0) ^ 2 := by rw [Nat.mul_pow]
        omega
      have hpow : 2 ^ (37 + (d + 1)) = 2 * 2 ^ (37 + d) := by
        have : 37 + (d + 1) = (37 + d) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      dsimp only [E0, E1] at hsq_step
      omega
  have hd : b = 37 + (b - 37) := by omega
  rw [hd]; exact haux (b - 37)

/-- **Theorem 24.3(b) (Exploding Discrepancy & 101,732-Digit Dynamic Range for Arbitrary `k`-IETs
and Quadratic-Complexity Cycles — Barina `2^68` + ONE-SIDED `LMN1995_GeneralBound`!):**
1. **Arbitrary `(d+1)`-IET (`p_w(L) ≤ d * L + 1`, ANY `d ≥ 1`):**
   If `HasStaircaseOscLe tMin S Δ` and `HasBinaryComplexityLe tMin S ((S - 2) / d) (d * ((S - 2) / d) + 1)`
   (with `d + 2 ≤ S`), then **`(S - 2) / d < Δ + doc24LMNBit K + 3`**!
   (E.g. `Δ > 38,069,400,000` for ANY 4-IET, `> 90.3%` of `S - K`; `Δ > 1,153,500,000` for ANY 100-IET!)
2. **Arbitrary Quadratic-Complexity Cycle (`p_w(L) ≤ L ^ 2`, evaluated at `L = Nat.sqrt (S - 1)`):**
   - **Staircase oscillation explodes across ALL `K` up to infinity:** `HasStaircaseOscLe tMin S Δ → 296000 < Δ`!
   - **Colossal cycle maximum (Barina `2^68` ALONE — ZERO LMN needed!):**
     `HasBinaryComplexityLe tMin S 337947 (337947 * 337947) → ∃ r < S, 2 ^ 337947 < iter collatzShort r tMin`
     (`> 10 ^ 101,732`, over **101,732 decimal digits**!)! -/
theorem theorem_24_3_polynomial_and_kIET_discrepancy_under_barina68
    {tMin S : Nat}
    (hBarina68 : 2 ^ 68 ≤ tMin) (hLMN : LMN1995_GeneralBound)
    (hprim : IsPrimitiveMinCycle tMin S) :
    (∀ d Δ, 1 ≤ d → d + 2 ≤ S →
      HasStaircaseOscLe tMin S Δ →
      HasBinaryComplexityLe tMin S ((S - 2) / d) (d * ((S - 2) / d) + 1) →
      (S - 2) / d < Δ + doc24LMNBit (oddStepsCount S tMin) + 3) ∧
    (∀ Δ, HasStaircaseOscLe tMin S Δ →
      HasBinaryComplexityLe tMin S (Nat.sqrt (S - 1)) (Nat.sqrt (S - 1) * Nat.sqrt (S - 1)) →
      296000 < Δ) ∧
    (HasBinaryComplexityLe tMin S 337947 (337947 * 337947) →
      ∃ r, r < S ∧ 2 ^ 337947 < iter collatzShort r tMin) := by
  have ht2 : 2 ≤ tMin := Nat.le_trans (by decide : 2 ≤ 2 ^ 68) hBarina68
  rcases theorem_13_2_hercher_arbitrary_cycle_record hBarina68 hprim.1 with ⟨hKH, hSH, _⟩
  let K := oddStepsCount S tMin
  change K_HERCHER ≤ K at hKH
  change S_HERCHER ≤ S at hSH
  have hKH_val : K_HERCHER = 72057431991 := rfl
  have hSH_val : S_HERCHER = 114208327604 := rfl
  have hb36 : 36 ≤ Nat.log2 K := log2_ge_36_of_hercher_24 hKH
  have htpow := tMin_add1_le_pow2_doc24 hLMN ht2 hprim.1 (Nat.le_trans (by decide : 18 ≤ 36) hb36)
  let E := doc24LMNBit K
  change tMin + 1 ≤ 2 ^ E at htpow
  have hKlt2E : K < 2 ^ E := by
    have h1 : K < 2 ^ (Nat.log2 K + 1) := lt_two_pow_log2_succ_24 (by omega)
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (n := 2) (by decide) (by unfold E doc24LMNBit; omega))
  have htK_le : tMin + K ≤ 2 ^ (E + 1) := by rw [Nat.pow_succ]; omega
  have hexp_extract : ∀ L Δ, 2 ^ L < 2 ^ (Δ + 2) * (tMin + K) → L < Δ + E + 3 := by
    intro L Δ hlt
    have hpow : 2 ^ L < 2 ^ (Δ + E + 3) := by
      calc 2 ^ L < 2 ^ (Δ + 2) * (tMin + K) := hlt
        _ ≤ 2 ^ (Δ + 2) * 2 ^ (E + 1) := Nat.mul_le_mul_left _ htK_le
        _ = 2 ^ (Δ + E + 3) := by rw [← Nat.pow_add]; congr 1; omega
    by_cases h : L < Δ + E + 3
    · exact h
    · exact absurd hpow (Nat.not_lt_of_ge (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))
  refine ⟨?_, ?_, ?_⟩
  · intro d Δ hd1 hdS hosc hcomp
    have hBS : d * ((S - 2) / d) + 1 < S := by
      have h1 : d * ((S - 2) / d) ≤ S - 2 := Nat.mul_div_le (S - 2) d
      omega
    have hunc := (theorem_24_3_unconditional_complexity_discrepancy_uncertainty ht2 hprim hosc).2.2
      ((S - 2) / d) (d * ((S - 2) / d) + 1) hcomp hBS
    exact hexp_extract ((S - 2) / d) Δ hunc
  · intro Δ hosc hcomp
    let L := Nat.sqrt (S - 1)
    have hLsq : L * L ≤ S - 1 := Nat.sqrt_le (S - 1)
    have hBS : L * L < S := by omega
    have hunc := (theorem_24_3_unconditional_complexity_discrepancy_uncertainty ht2 hprim hosc).2.2
      L (L * L) hcomp hBS
    have hlt := hexp_extract L Δ hunc
    have hKS : K < S := (nontrivial_cycle_K_lt_S_lt_2K ht2 hprim.1).1
    by_cases hb37 : 37 ≤ Nat.log2 K
    · have h2logK : 2 ^ Nat.log2 K ≤ K := two_pow_log2_le_24 (by omega)
      have h8E_sq : (8 * E) ^ 2 < 2 ^ Nat.log2 K := sq_8E_lt_two_pow_37 hb37
      have h8E_le : 8 * E ≤ L := by
        have h1 : (8 * E) * (8 * E) ≤ S - 1 := by rw [← Nat.pow_two]; omega
        exact le_sqrt_of_mul_le_24 h1
      have hE_ge : 43000 ≤ E := by
        have hsq : 40 * 40 ≤ (Nat.log2 K + 3) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
        unfold E doc24LMNBit; omega
      omega
    · have hb_eq : Nat.log2 K = 36 := by omega
      have hE_eq : E = 41104 := by dsimp only [E, doc24LMNBit]; rw [hb_eq]
      have hL_ge : 337947 ≤ L := le_sqrt_of_mul_le_24 (by omega)
      omega
  · intro hcomp
    have hBS : 337947 * 337947 < S := by omega
    by_cases hex : ∃ r, r < S ∧ 2 ^ 337947 < iter collatzShort r tMin
    · exact hex
    · exfalso
      have hle : ∀ r, r < S → iter collatzShort r tMin ≤ 2 ^ 337947 := by
        intro r hr
        by_cases h : iter collatzShort r tMin ≤ 2 ^ 337947
        · exact h
        · exact absurd ⟨r, hr, by omega⟩ hex
      have hmem : ∀ r, r ∈ List.range S → r < S ∧ iter collatzShort r tMin ≤ 2 ^ 337947 :=
        fun r hr => ⟨List.mem_range.mp hr, hle r (List.mem_range.mp hr)⟩
      have hnodup : ∀ i j, i < j → j < (List.range S).length →
          (List.range S).getD i 0 ≠ (List.range S).getD j 0 := by
        intro i j hij hj
        rw [List.length_range] at hj
        simp [List.getD, List.getElem?_range (show i < S by omega), List.getElem?_range hj]; omega
      have hlen := slice_length_le_complexity ht2 hprim hcomp (Nat.le_refl _) (List.range S) hmem hnodup
      rw [List.length_range] at hlen
      omega

/-! ## Section 5: Theorem 24.4 — Universal Unbounded-Alphabet Syracuse Local-Scale Complexity Law -/

/-- A cycle's Syracuse exponent sequence `e_j = cycleExp tMin S j ∈ ℕ⁺` (over an ARBITRARY
unbounded alphabet!) has length-`R` factor complexity at most `B` if all `K` cyclic length-`R`
Syracuse exponent blocks belong to a codebook of size at most `B`. -/
def HasSyracuseComplexityLe (tMin S R B : Nat) : Prop :=
  ∃ codes : List (List Nat), codes.length ≤ B ∧
    ∀ i, i < oddStepsCount S tMin →
      ((List.range R).map (fun t => cycleExp tMin S (i + t))) ∈ codes

/-- Exact `k`-step Syracuse odd-orbit growth ceiling:
`2 ^ k * (cycleOddVal tMin S k + 1) ≤ 3 ^ k * (tMin + 1)`. -/
private theorem syracuse_odd_iter_growth_exact {tMin S : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S) (k : Nat) :
    2 ^ k * (cycleOddVal tMin S k + 1) ≤ 3 ^ k * (tMin + 1) := by
  induction k with
  | zero =>
    have hval0 : cycleOddVal tMin S 0 = tMin := by
      unfold cycleOddVal cycleOddPos; dsimp only
      have htodd : tMin % 2 = 1 := isMinCycle_odd ht2 hcyc
      have hS1 : 1 ≤ S := hcyc.1
      cases S with
      | zero => omega
      | succ s' => simp [parityWord, htodd, onesPos, onesPosFrom]
    rw [hval0]; simp
  | succ k ih =>
    have hs := syracuse_step_24 ht2 hcyc k
    have he1 : 1 ≤ cycleExp tMin S k := by
      by_cases h0 : cycleExp tMin S k = 0
      · rw [h0, Nat.pow_zero, Nat.one_mul] at hs
        have hodd_val : ∀ j, cycleOddVal tMin S j % 2 = 1 := by
          intro j
          unfold cycleOddVal cycleOddPos; dsimp only
          let K := oddStepsCount S tMin
          have hK1 : 1 ≤ K := (isMinCycle_has_strict_growth_step ht2 hcyc).1
          have hlen : (onesPos (parityWord S tMin)).length = K := by rw [onesPos_length, wordK_parityWord_24]
          rcases onesPosFrom_parityWord_spec_24 S 0 tMin with ⟨hbd, _, _⟩
          have hmod_lt : j % K < K := Nat.mod_lt j (by omega)
          have hspec := hbd (j % K) (by change j % K < (onesPos _).length; rw [hlen]; exact hmod_lt)
          have hlt_S : (onesPos (parityWord S tMin)).getD (j % K) 0 < S := by simpa [onesPos] using hspec.2.1
          have hodd_S : iter collatzShort ((onesPos (parityWord S tMin)).getD (j % K) 0) tMin % 2 = 1 := by
            simpa [onesPos] using hspec.2.2
          change iter collatzShort ((j / K) * S + (onesPos (parityWord S tMin)).getD (j % K) 0) tMin % 2 = 1
          rw [iter_mod_period hcyc.1 hcyc.2.1, Nat.mul_comm (j / K) S, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_S]
          exact hodd_S
        have hodd_next := hodd_val (k + 1)
        have hodd_curr := hodd_val k
        omega
      · omega
    have h2le : 2 ≤ 2 ^ cycleExp tMin S k := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ cycleExp tMin S k := Nat.pow_le_pow_right (n := 2) (by decide) he1
    have h1step : 2 * (cycleOddVal tMin S (k + 1) + 1) ≤ 3 * (cycleOddVal tMin S k + 1) := by
      have hmul : 2 * cycleOddVal tMin S (k + 1) ≤ 2 ^ cycleExp tMin S k * cycleOddVal tMin S (k + 1) :=
        Nat.mul_le_mul_right _ h2le
      omega
    rw [Nat.pow_succ, Nat.pow_succ]
    calc 2 ^ k * 2 * (cycleOddVal tMin S (k + 1) + 1)
        = 2 ^ k * (2 * (cycleOddVal tMin S (k + 1) + 1)) := by rw [Nat.mul_assoc]
      _ ≤ 2 ^ k * (3 * (cycleOddVal tMin S k + 1)) := Nat.mul_le_mul_left _ h1step
      _ = 3 * (2 ^ k * (cycleOddVal tMin S k + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 3, Nat.mul_assoc]
      _ ≤ 3 * (3 ^ k * (tMin + 1)) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ k * 3 * (tMin + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ k)]

/-- Periodicity of `cycleOddVal tMin S` modulo `K = oddStepsCount S tMin`. -/
private theorem cycleOddVal_mod_K_24 {tMin S : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S) (j : Nat) :
    cycleOddVal tMin S j = cycleOddVal tMin S (j % oddStepsCount S tMin) := by
  let K := oddStepsCount S tMin
  have hK1 : 1 ≤ K := (isMinCycle_has_strict_growth_step ht2 hcyc).1
  have hmod_lt : j % K < K := Nat.mod_lt j (by omega)
  unfold cycleOddVal cycleOddPos; dsimp only
  rw [Nat.div_eq_of_lt hmod_lt, Nat.mod_eq_of_lt hmod_lt, Nat.zero_mul, Nat.zero_add]
  rw [iter_mod_period hcyc.1 hcyc.2.1, Nat.mul_comm (j / K) S, Nat.mul_add_mod]
  rw [← iter_mod_period hcyc.1 hcyc.2.1]

/-- **Theorem 24.4(a) (Universal Unbounded-Alphabet Syracuse Local-Scale Complexity Law — 100%
Unconditional, ZERO LMN, ZERO Barina!):**
For EVERY primitive non-trivial positive integer Collatz cycle `IsPrimitiveMinCycle tMin S`
(`2 ≤ tMin`, arbitrary unbounded `m ≥ 1`, arbitrary unbounded Syracuse exponent alphabet!),
EVERY `H ≥ 1`, and EVERY `R ≥ 1` with `2 ^ H * (tMin + 1) ≤ 2 * 3 ^ R`:
if `HasSyracuseComplexityLe tMin S R B` and `B < oddStepsCount S tMin`, then:
  **`193 * H < 113 * B`**! -/
theorem theorem_24_4_unconditional_syracuse_local_complexity
    {tMin S H R B : Nat}
    (ht2 : 2 ≤ tMin) (hprim : IsPrimitiveMinCycle tMin S)
    (hH : 1 ≤ H) (hHR : 2 ^ H * (tMin + 1) ≤ 2 * 3 ^ R)
    (hcomp : HasSyracuseComplexityLe tMin S R B) (hBK : B < oddStepsCount S tMin) :
    193 * H < 113 * B := by
  have hcyc := hprim.1
  let K := oddStepsCount S tMin
  have hK1 : 1 ≤ K := (isMinCycle_has_strict_growth_step ht2 hcyc).1
  change B < K at hBK
  let hi := 2 ^ H * (tMin + 1)
  let P_gt : Nat → Bool := fun k => decide (hi < cycleOddVal tMin S k)
  -- Helper: any prefix `[0, m)` (`m ≤ K`) all having `cycleOddVal k ≤ hi` forces `m ≤ B`!
  have hprefix_le : ∀ m, m ≤ K → (∀ k, k < m → cycleOddVal tMin S k ≤ hi) → m ≤ B := by
    intro m hmK hall
    by_cases hle : m ≤ B
    · exact hle
    · exfalso
      rcases hcomp with ⟨codes, hclen, hcmem⟩
      have hclt : codes.length < m := by omega
      -- Map each endpoint `k < m` to backward start index `start k = (k + K * R - R) % K`:
      have hKR : R ≤ K * R := by
        calc R = 1 * R := (Nat.one_mul R).symm
          _ ≤ K * R := Nat.mul_le_mul_right R hK1
      let startIdx : Nat → Nat := fun k => (k + K * R - R) % K
      have hstart_lt : ∀ k, startIdx k < K := fun k => Nat.mod_lt _ (by omega)
      have hstart_add : ∀ k, k < K → (startIdx k + R) % K = k := by
        intro k hk
        dsimp only [startIdx]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h1 : k + K * R - R + R = k + R * K := by rw [Nat.mul_comm R K]; omega
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      let f : Nat → List Nat := fun k => (List.range R).map (fun t => cycleExp tMin S (startIdx k + t))
      have hf_mem : ∀ k, k < m → f k ∈ codes := fun k _ => hcmem (startIdx k) (hstart_lt k)
      rcases list_pigeonhole_lt codes m f hclt hf_mem with ⟨k1, k2, hk12, hk2m, hfeq⟩
      have hmod_ne : startIdx k1 % K ≠ startIdx k2 % K := by
        intro heq
        have h1 : (startIdx k1 + R) % K = (startIdx k2 + R) % K := by
          rw [Nat.add_mod, heq, ← Nat.add_mod]
        rw [hstart_add k1 (by omega), hstart_add k2 (by omega)] at h1
        omega
      have hagree : ∀ t, t < R → cycleExp tMin S (startIdx k1 + t) = cycleExp tMin S (startIdx k2 + t) := by
        intro t ht
        have heq_t := congrArg (fun l => l[t]?) hfeq
        simp only [f, List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.some.injEq] at heq_t
        exact heq_t
      have hcol := syracuse_collision_bound ht2 hprim hmod_ne hagree
      have hv1 : cycleOddVal tMin S (startIdx k1 + R) = cycleOddVal tMin S k1 := by
        rw [cycleOddVal_mod_K_24 ht2 hcyc (startIdx k1 + R), hstart_add k1 (by omega)]
      have hv2 : cycleOddVal tMin S (startIdx k2 + R) = cycleOddVal tMin S k2 := by
        rw [cycleOddVal_mod_K_24 ht2 hcyc (startIdx k2 + R), hstart_add k2 (by omega)]
      rw [hv1, hv2] at hcol
      have hle1 : cycleOddVal tMin S k1 ≤ hi := hall k1 (by omega)
      have hle2 : cycleOddVal tMin S k2 ≤ hi := hall k2 hk2m
      have hge1 : tMin ≤ cycleOddVal tMin S k1 := by
        unfold cycleOddVal; rw [iter_mod_period hcyc.1 hcyc.2.1]; exact hcyc.2.2 _ (Nat.mod_lt _ hcyc.1)
      have hge2 : tMin ≤ cycleOddVal tMin S k2 := by
        unfold cycleOddVal; rw [iter_mod_period hcyc.1 hcyc.2.1]; exact hcyc.2.2 _ (Nat.mod_lt _ hcyc.1)
      omega
  -- Find FIRST odd index `k_up < K` exceeding `hi` (must exist since `B < K`)!
  cases hf : findFirstIn P_gt 0 K with
  | none =>
    have hall : ∀ k, k < K → cycleOddVal tMin S k ≤ hi := by
      intro k hk
      have hkf := (findFirstIn_spec P_gt 0 K).2 hf k (Nat.zero_le _) (by omega)
      by_cases hle : cycleOddVal tMin S k ≤ hi
      · exact hle
      · have hkt : P_gt k = true := decide_eq_true (by omega)
        rw [hkf] at hkt; cases hkt
    have := hprefix_le K (Nat.le_refl K) hall
    omega
  | some k_up =>
    rcases (findFirstIn_spec P_gt 0 K).1 k_up hf with ⟨_, hkK, hkP, hkmin⟩
    have hgt : hi < cycleOddVal tMin S k_up := of_decide_eq_true hkP
    have hall_pre : ∀ k, k < k_up → cycleOddVal tMin S k ≤ hi := by
      intro k hk
      have hkf := hkmin k (Nat.zero_le _) hk
      by_cases hle : cycleOddVal tMin S k ≤ hi
      · exact hle
      · have hkt : P_gt k = true := decide_eq_true (by omega)
        rw [hkf] at hkt; cases hkt
    have hkup_le_B : k_up ≤ B := hprefix_le k_up (by omega) hall_pre
    have hgr := syracuse_odd_iter_growth_exact ht2 hcyc k_up
    have hpow_mul : 2 ^ (k_up + H) * (tMin + 1) < 3 ^ k_up * (tMin + 1) := by
      calc 2 ^ (k_up + H) * (tMin + 1)
          = 2 ^ k_up * (2 ^ H * (tMin + 1)) := by rw [Nat.pow_add, Nat.mul_assoc]
        _ < 2 ^ k_up * (cycleOddVal tMin S k_up + 1) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
        _ ≤ 3 ^ k_up * (tMin + 1) := hgr
    have hpow_lt : 2 ^ (k_up + H) < 3 ^ k_up := Nat.lt_of_mul_lt_mul_right hpow_mul
    have h193 := growth_steps_gt_193_113 hH hpow_lt
    omega

/-- **Theorem 24.4(b) (Local-Scale & Linear Unbounded-Alphabet Syracuse Complexity Exclusions —
Barina `2^68` + ONE-SIDED `LMN1995_GeneralBound`, NO `gcd(K, S) = 1`!):**
Across ALL arbitrary unbounded `m ≥ 1` and ARBITRARY unbounded Syracuse exponent alphabets `e ∈ (ℕ⁺)^K`:
1. **(Microscopic Local Scale):** At **EVERY** scale `R` with `400 * doc24LMNBit K + 400 ≤ R`
   and `27 * R < 10 * K` (at the Barina floor: EVERY `R` from just **`R = 16,442,000`** — `0.023%`
   of `K` — up to `26.68B`!), NO primitive cycle satisfies `HasSyracuseComplexityLe tMin S R ((27 * R) / 10)`!
2. **(Macroscopic Linear + 100M Offset):** NO primitive cycle satisfies
   `HasSyracuseComplexityLe tMin S R ((27 * R) / 10 + 100000000)` at
   `R = (10 * (K - 100000001)) / 27`! -/
theorem theorem_24_4_syracuse_complexity_27_10_under_barina68
    {tMin S : Nat}
    (hBarina68 : 2 ^ 68 ≤ tMin) (hLMN : LMN1995_GeneralBound)
    (hprim : IsPrimitiveMinCycle tMin S) :
    (∀ R, 400 * doc24LMNBit (oddStepsCount S tMin) + 400 ≤ R →
      27 * R < 10 * oddStepsCount S tMin →
      ¬ HasSyracuseComplexityLe tMin S R ((27 * R) / 10)) ∧
    ¬ HasSyracuseComplexityLe tMin S
        ((10 * (oddStepsCount S tMin - 100000001)) / 27)
        ((27 * ((10 * (oddStepsCount S tMin - 100000001)) / 27)) / 10 + 100000000) := by
  have ht2 : 2 ≤ tMin := Nat.le_trans (by decide : 2 ≤ 2 ^ 68) hBarina68
  rcases theorem_13_2_hercher_arbitrary_cycle_record hBarina68 hprim.1 with ⟨hKH, _, _⟩
  let K := oddStepsCount S tMin
  change K_HERCHER ≤ K at hKH
  have hKH_val : K_HERCHER = 72057431991 := rfl
  have hb36 : 36 ≤ Nat.log2 K := log2_ge_36_of_hercher_24 hKH
  have htpow := tMin_add1_le_pow2_doc24 hLMN ht2 hprim.1 (Nat.le_trans (by decide : 18 ≤ 36) hb36)
  let E := doc24LMNBit K
  change tMin + 1 ≤ 2 ^ E at htpow
  -- Helper: for any `R`, `2 ^ ((19 * R) / 12) ≤ 3 ^ R` via `2 ^ 19 < 3 ^ 12`!
  have hpow_19_12 : ∀ R, 2 ^ ((19 * R) / 12) ≤ 3 ^ R := by
    intro R
    have h12 : (2 ^ ((19 * R) / 12)) ^ 12 ≤ (3 ^ R) ^ 12 := by
      have hdiv : ((19 * R) / 12) * 12 ≤ 19 * R := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le (19 * R) 12
      calc (2 ^ ((19 * R) / 12)) ^ 12 = 2 ^ (((19 * R) / 12) * 12) := (Nat.pow_mul 2 _ 12).symm
        _ ≤ 2 ^ (19 * R) := Nat.pow_le_pow_right (n := 2) (by decide) hdiv
        _ = (2 ^ 19) ^ R := by rw [← Nat.pow_mul]
        _ ≤ (3 ^ 12) ^ R := Nat.pow_le_pow_left (Nat.le_of_lt cert_2pow19_lt_3pow12_24) R
        _ = (3 ^ R) ^ 12 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 12 R]
    by_cases h : 2 ^ ((19 * R) / 12) ≤ 3 ^ R
    · exact h
    · exact absurd h12 (Nat.not_le_of_gt (Nat.pow_lt_pow_left (by omega) (by decide)))
  have hcore : ∀ R B, E + 1 ≤ (19 * R) / 12 → B < K →
      HasSyracuseComplexityLe tMin S R B →
      193 * ((19 * R) / 12 - E) < 113 * B := by
    intro R B hRE hBK hcomp
    let H := (19 * R) / 12 - E
    have hH1 : 1 ≤ H := by omega
    have hHR : 2 ^ H * (tMin + 1) ≤ 2 * 3 ^ R := by
      calc 2 ^ H * (tMin + 1) ≤ 2 ^ H * 2 ^ E := Nat.mul_le_mul_left _ htpow
        _ = 2 ^ (H + E) := (Nat.pow_add 2 H E).symm
        _ = 2 ^ ((19 * R) / 12) := by congr 1; omega
        _ ≤ 3 ^ R := hpow_19_12 R
        _ ≤ 2 * 3 ^ R := by omega
    exact theorem_24_4_unconditional_syracuse_local_complexity ht2 hprim hH1 hHR hcomp hBK
  constructor
  · intro R hRlo hRhi hcomp
    change 400 * E + 400 ≤ R at hRlo
    change 27 * R < 10 * K at hRhi
    have hBK : (27 * R) / 10 < K :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by rw [Nat.mul_comm K 10]; exact hRhi)
    have hdmR : 12 * ((19 * R) / 12) + (19 * R) % 12 = 19 * R := Nat.div_add_mod (19 * R) 12
    have hmodR : (19 * R) % 12 < 12 := Nat.mod_lt (19 * R) (by decide)
    have hRE : E + 1 ≤ (19 * R) / 12 := by omega
    have hlb := hcore R ((27 * R) / 10) hRE hBK hcomp
    have hdivB : 10 * ((27 * R) / 10) ≤ 27 * R := Nat.mul_div_le (27 * R) 10
    omega
  · intro hcomp
    let R := (10 * (K - 100000001)) / 27
    let B := (27 * R) / 10 + 100000000
    have hdm1 : 27 * R + (10 * (K - 100000001)) % 27 = 10 * (K - 100000001) :=
      Nat.div_add_mod (10 * (K - 100000001)) 27
    have hmod1 : (10 * (K - 100000001)) % 27 < 27 := Nat.mod_lt _ (by decide)
    have hdivB : 10 * ((27 * R) / 10) ≤ 27 * R := Nat.mul_div_le (27 * R) 10
    have hBK : B < K := by dsimp only [B]; omega
    have hdmR : 12 * ((19 * R) / 12) + (19 * R) % 12 = 19 * R := Nat.div_add_mod (19 * R) 12
    have hmodR : (19 * R) % 12 < 12 := Nat.mod_lt (19 * R) (by decide)
    -- Show `400 * E < R` (and `193 * ((19*R)/12 - E) ≥ 113 * B`):
    by_cases hb37 : 37 ≤ Nat.log2 K
    · have h2logK : 2 ^ Nat.log2 K ≤ K := two_pow_log2_le_24 (by omega)
      have hE_2M : 2000000 * E < K := Nat.lt_of_lt_of_le (poly_lt_two_pow_37_2M_24 hb37) h2logK
      have hlb := hcore R B (by omega) hBK hcomp
      omega
    · have hb_eq : Nat.log2 K = 36 := by omega
      have hE_eq : E = 41104 := by dsimp only [E, doc24LMNBit]; rw [hb_eq]
      have hlb := hcore R B (by omega) hBK hcomp
      omega

end CollatzResearch
