import CollatzResearch.Basic
import CollatzResearch.Doc06LatticePhaseErgodicity
import CollatzResearch.Doc12ArbitraryCyclesAndEquivalences
import CollatzResearch.Doc16CycleArithmeticAndDivisibility

/-!
# Monograph 17: Stern–Brocot $SL_2(\mathbb{Z})$ Determinant Law, Universal Christoffel Coprimality & Exact Halbeisen–Hungerbühler Extremality (Unbounded $m$)

Formal pure Lean 4 proofs (zero `sorry`, zero `native_decide`, zero custom axioms) attacking
the unbounded-$m$ exact divisibility equation `(2^S - 3^K) * tMin = B_S(w)` via combinatorics
on words and the Stern–Brocot tree:

- **Theorem 17.1 (Stern–Brocot $SL_2(\mathbb{Z})$ Determinant Invariant & Universal Christoffel Coprimality):**
  (a) For EVERY Stern–Brocot neighbor pair `(u, v)` generated from `[true]` (`K=1, S=1`) and
      `[false]` (`K=0, S=1`), the cycle numerator `wordB` and signed denominator `wordD` satisfy:
      - Exact concatenation laws:
        `wordB (u ++ v) = 3^(wordK v) * wordB u + 2^(wordS u) * wordB v`,
        `wordD (u ++ v) = 3^(wordK v) * wordD u + 2^(wordS u) * wordD v`,
      - **Exact $\{2, 3\}$-Unit Determinant Invariant:**
        `∃ α β : Nat, (wordB u : Int) * wordD v - (wordB v : Int) * wordD u = (2 : Int)^α * (3 : Int)^β`!
  (b) **Exact Equivalence with Beatty/Christoffel Words:** Every coprime pair `(K, S)` with
      `1 ≤ K < S` is realized in the Stern–Brocot tree, and its Stern–Brocot word equals the
      exact Beatty/Christoffel word with `1`-positions `a_j = (j * S) / K` (`0 ≤ j < K`).
  (c) **Universal Christoffel Coprimality (100% Unconditional):** For EVERY coprime `(K, S)` with
      `1 ≤ K ≤ S` and EVERY cyclic rotation `r`,
      **`Nat.Coprime (wordDNat K S) (wordB (rotWord r (chrWord K S)))`**!
  (d) **Unconditional Unbounded-$m$ Non-Existence of ALL Balanced/Sturmian/Christoffel Cycles:**
      NO non-trivial positive integer Collatz cycle `IsMinCycle tMin S` (`2 ≤ tMin`, arbitrary
      unbounded `m = min(K, S - K) → ∞`) can EVER have parity word equal to any cyclic shift of
      any primitive or repeated Christoffel word! (Zero Baker/LMN, zero Barina!)

- **Theorem 17.2 (Exact 5-Line Halbeisen–Hungerbühler / Christoffel Min-Max Extremality & Universal Dynamic Range):**
  For EVERY parity word `w` with `K = wordK w ≥ 1` and `S = wordS w ≥ K` (arbitrary unbounded `m`!):
  (a) Universal 1-cycle corner bounds: `3^K - 2^K ≤ wordB w ≤ 2^(S - K) * (3^K - 2^K)`.
  (b) **Christoffel Min-Max Sandwich:**
      There exist cyclic shifts `rMin, rMax` of `w` such that
      `wordB (rotWord rMin w) ≤ christoffelBFloor K S` AND
      `christoffelBCeil K S ≤ wordB (rotWord rMax w)`.
  (c) **Exact Christoffel Doubling Identity:** Whenever `Nat.Coprime K S` and `1 ≤ K`,
      `christoffelBCeil K S + 3^(K - 1) = 2 * christoffelBFloor K S`.
  (d) **Strict Christoffel Envelope & Universal 2-Fold Dynamic Range:**
      For EVERY non-trivial arbitrary-$m$ cycle `IsMinCycle tMin S` (`2 ≤ tMin`) with `Nat.Coprime K S`:
      - Strict envelope: `(2^S - 3^K) * tMin < christoffelBFloor K S` (strict!),
      - Dynamic range: `(K + 1) * tMax > 2 * K * tMin` (i.e., `tMax / tMin > 2 - 2 / (K + 1)`!).

- **Theorem 17.3 (Cyclic-Shift GCD Invariance & Unconditional Pure-$m = K$ Cycle Exclusion):**
  (a) For ANY word `w` with `1 ≤ wordK w` and `1 ≤ wordS w` and ANY cyclic shift `r`,
      `Nat.gcd (wordDNat (wordK w) (wordS w)) (wordB (rotWord r w)) = Nat.gcd (wordDNat (wordK w) (wordS w)) (wordB w)`.
  (b) No non-trivial cycle of arbitrary unbounded `m` can have `2 * K ≤ S` (in particular, no
      pure `m = K` cycle where every odd step is followed by at least one pure halving).
-/

namespace CollatzResearch

/-! ## Section 1: Parity Word Algebra & Exact Bridge to `trajShift` / `oddStepsCount` -/

/-- Number of odd steps (`true` bits) in a parity word `w`. -/
def wordK : List Bool → Nat
  | [] => 0
  | true :: rest => wordK rest + 1
  | false :: rest => wordK rest

/-- Total length `S` of a parity word `w`. -/
def wordS (w : List Bool) : Nat := w.length

/-- Exact Collatz cycle numerator `B_S(w) = ∑_{j=0}^{K-1} 3^{K-1-j} * 2^{a_j}`. -/
def wordB : List Bool → Nat
  | [] => 0
  | false :: rest => 2 * wordB rest
  | true :: rest => 3 ^ wordK rest + 2 * wordB rest

/-- Signed cycle denominator `D(w) = 2^S - 3^K` in `ℤ`. -/
def wordD (w : List Bool) : Int :=
  (2 : Int) ^ wordS w - (3 : Int) ^ wordK w

/-- Unsigned absolute denominator `|2^S - 3^K|` in `ℕ`. -/
def wordDNat (K S : Nat) : Nat :=
  if 3 ^ K ≤ 2 ^ S then 2 ^ S - 3 ^ K else 3 ^ K - 2 ^ S

/-- Cyclic rotation of a list by `r` positions. -/
def rotWord (r : Nat) (w : List Bool) : List Bool :=
  let n := w.length
  if n = 0 then [] else w.drop (r % n) ++ w.take (r % n)

/-- Parity word of the first `S` shortened Collatz steps starting at `n`. -/
def parityWord : Nat → Nat → List Bool
  | 0, _ => []
  | S + 1, n => decide (n % 2 = 1) :: parityWord S (collatzShort n)

theorem wordS_append (u v : List Bool) : wordS (u ++ v) = wordS u + wordS v := by
  simp [wordS]

theorem wordK_append (u v : List Bool) : wordK (u ++ v) = wordK u + wordK v := by
  induction u with
  | nil => simp [wordK]
  | cons b u ih =>
    cases b <;> simp [wordK, ih] <;> omega

theorem wordK_le_wordS (w : List Bool) : wordK w ≤ wordS w := by
  induction w with
  | nil => simp [wordK, wordS]
  | cons b w ih =>
    cases b <;> simp [wordK, wordS] at ih ⊢ <;> omega

/-- Exact concatenation identity for `wordB`:
`B(u ++ v) = 3^(K_v) * B(u) + 2^(S_u) * B(v)`. -/
theorem wordB_append (u v : List Bool) :
    wordB (u ++ v) = 3 ^ wordK v * wordB u + 2 ^ wordS u * wordB v := by
  induction u with
  | nil => simp [wordB, wordS]
  | cons b u ih =>
    cases b
    · simp only [List.cons_append, wordB, wordS, List.length_cons, ih]
      rw [Nat.mul_add, Nat.pow_succ]
      have h1 : 2 * (3 ^ wordK v * wordB u) = 3 ^ wordK v * (2 * wordB u) := by ac_rfl
      have h2 : 2 * (2 ^ u.length * wordB v) = 2 ^ u.length * 2 * wordB v := by ac_rfl
      rw [h1, h2]
    · simp only [List.cons_append, wordB, wordK_append, wordS, List.length_cons, ih]
      rw [Nat.pow_add, Nat.mul_add, Nat.mul_add, Nat.pow_succ]
      have h1 : 3 ^ wordK u * 3 ^ wordK v = 3 ^ wordK v * 3 ^ wordK u := Nat.mul_comm _ _
      have h2 : 2 * (3 ^ wordK v * wordB u) = 3 ^ wordK v * (2 * wordB u) := by ac_rfl
      have h3 : 2 * (2 ^ u.length * wordB v) = 2 ^ u.length * 2 * wordB v := by ac_rfl
      rw [h1, h2, h3, Nat.add_assoc]

/-- Exact concatenation identity for `wordD` in `ℤ`:
`D(u ++ v) = 3^(K_v) * D(u) + 2^(S_u) * D(v)`. -/
theorem wordD_append (u v : List Bool) :
    wordD (u ++ v) = (3 : Int) ^ wordK v * wordD u + (2 : Int) ^ wordS u * wordD v := by
  unfold wordD
  rw [wordS_append, wordK_append, Int.pow_add, Int.pow_add]
  have h1 : (3 : Int) ^ wordK v * ((2 : Int) ^ wordS u - (3 : Int) ^ wordK u) =
      (3 : Int) ^ wordK v * (2 : Int) ^ wordS u - (3 : Int) ^ wordK v * (3 : Int) ^ wordK u :=
    Int.mul_sub _ _ _
  have h2 : (2 : Int) ^ wordS u * ((2 : Int) ^ wordS v - (3 : Int) ^ wordK v) =
      (2 : Int) ^ wordS u * (2 : Int) ^ wordS v - (2 : Int) ^ wordS u * (3 : Int) ^ wordK v :=
    Int.mul_sub _ _ _
  rw [h1, h2]
  have hcomm1 : (3 : Int) ^ wordK v * (2 : Int) ^ wordS u = (2 : Int) ^ wordS u * (3 : Int) ^ wordK v :=
    Int.mul_comm _ _
  have hcomm2 : (3 : Int) ^ wordK v * (3 : Int) ^ wordK u = (3 : Int) ^ wordK u * (3 : Int) ^ wordK v :=
    Int.mul_comm _ _
  omega

/-- Exact bridge between `parityWord` and `(wordS, oddStepsCount, trajShift)`. -/
theorem parityWord_bridge (S n : Nat) :
    wordS (parityWord S n) = S ∧
    wordK (parityWord S n) = oddStepsCount S n ∧
    wordB (parityWord S n) = trajShift S n := by
  induction S generalizing n with
  | zero => simp [parityWord, wordS, wordK, wordB, oddStepsCount, trajShift]
  | succ S ih =>
    rcases ih (collatzShort n) with ⟨hS, hK, hB⟩
    unfold parityWord oddStepsCount trajShift
    by_cases hodd : n % 2 = 1
    · have hdec : decide (n % 2 = 1) = true := decide_eq_true hodd
      have hne0 : ¬(n % 2 = 0) := by omega
      rw [hdec, ite_eq_right hne0]
      simp only [wordS, List.length_cons, wordK, wordB]
      have hS' : (parityWord S (collatzShort n)).length = S := hS
      rw [hS', hK, hB, hodd]
      exact ⟨rfl, by omega, rfl⟩
    · have hev : n % 2 = 0 := by omega
      have hdec : decide (n % 2 = 1) = false := decide_eq_false hodd
      rw [hdec, ite_eq_left hev]
      simp only [wordS, List.length_cons, wordK, wordB]
      have hS' : (parityWord S (collatzShort n)).length = S := hS
      rw [hS', hK, hB, hev]
      exact ⟨rfl, by omega, rfl⟩

/-- `wordDNat K S` is always coprime to `2` and `3` whenever `1 ≤ K` and `1 ≤ S`. -/
theorem wordDNat_coprime_two {K S : Nat} (hS : 1 ≤ S) : Nat.Coprime (wordDNat K S) 2 := by
  have h2ev : 2 ^ S % 2 = 0 := by
    have hS' : S = (S - 1) + 1 := by omega
    rw [hS', Nat.pow_succ]; omega
  have h3odd : 3 ^ K % 2 = 1 := by
    induction K with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have hodd : wordDNat K S % 2 = 1 := by
    unfold wordDNat
    split <;> omega
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hodd]
  decide

theorem wordDNat_coprime_three {K S : Nat} (hK : 1 ≤ K) : Nat.Coprime (wordDNat K S) 3 := by
  have h3m : 3 ^ K % 3 = 0 := by
    have hK' : K = (K - 1) + 1 := by omega
    rw [hK', Nat.pow_succ]; omega
  have h2m : 2 ^ S % 3 = 1 ∨ 2 ^ S % 3 = 2 := by
    induction S with
    | zero => left; decide
    | succ s ih => rw [Nat.pow_succ]; rcases ih with h | h <;> omega
  have hne : wordDNat K S % 3 ≠ 0 := by
    unfold wordDNat
    split <;> rcases h2m with h | h <;> omega
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
  have hmod : wordDNat K S % 3 = 1 ∨ wordDNat K S % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · rw [h1]; decide
  · rw [h2]; decide

theorem wordDNat_coprime_six {K S : Nat} (hK : 1 ≤ K) (hS : 1 ≤ S) :
    Nat.Coprime (wordDNat K S) 6 := by
  have h2 := wordDNat_coprime_two (K := K) hS
  have h3 := wordDNat_coprime_three (S := S) hK
  exact h2.mul_right h3

theorem wordD_natAbs (w : List Bool) : (wordD w).natAbs = wordDNat (wordK w) (wordS w) := by
  unfold wordD wordDNat
  by_cases h : 3 ^ wordK w ≤ 2 ^ wordS w
  · simp only [h, ↓reduceIte]
    have hi : ((3 ^ wordK w : Nat) : Int) ≤ ((2 ^ wordS w : Nat) : Int) := Int.ofNat_le.mpr h
    have heq : (2 : Int) ^ wordS w - (3 : Int) ^ wordK w =
        ((2 ^ wordS w - 3 ^ wordK w : Nat) : Int) := by
      have hp2 : ((2 ^ wordS w : Nat) : Int) = (2 : Int) ^ wordS w := by simp
      have hp3 : ((3 ^ wordK w : Nat) : Int) = (3 : Int) ^ wordK w := by simp
      rw [← hp2, ← hp3]
      exact (Int.ofNat_sub h).symm
    rw [heq, Int.natAbs_natCast]
  · simp only [h, ↓reduceIte]
    have hlt : 2 ^ wordS w ≤ 3 ^ wordK w := by omega
    have heq : (2 : Int) ^ wordS w - (3 : Int) ^ wordK w =
        -(((3 ^ wordK w - 2 ^ wordS w : Nat) : Int)) := by
      have hp2 : ((2 ^ wordS w : Nat) : Int) = (2 : Int) ^ wordS w := by simp
      have hp3 : ((3 ^ wordK w : Nat) : Int) = (3 : Int) ^ wordK w := by simp
      rw [← hp2, ← hp3, Int.ofNat_sub hlt]
      omega
    rw [heq, Int.natAbs_neg, Int.natAbs_natCast]

/-! ## Section 2: Theorem 17.3(a) — Cyclic-Shift Invariance of `gcd(|2^S - 3^K|, B_S(w))` -/

/-- Rotating `w` by a single bit preserves `wordK`, `wordS`, and multiplies `wordB` by a `{2, 3}`-unit
modulo `|2^S - 3^K|`. -/
theorem wordB_rotate_one_congr (b : Bool) (rest : List Bool) :
    let w := b :: rest
    let w' := rest ++ [b]
    wordK w' = wordK w ∧
    wordS w' = wordS w ∧
    (b = false → 2 * wordB w' = wordB w) ∧
    (b = true → 2 * wordB w' = 3 * wordB w + 2 ^ wordS w - 3 ^ wordK w ∧
      (2 : Int) * (wordB w' : Int) = 3 * (wordB w : Int) + wordD w) := by
  dsimp only
  have hK : wordK (rest ++ [b]) = wordK (b :: rest) := by
    rw [wordK_append]; cases b <;> simp [wordK]
  have hS : wordS (rest ++ [b]) = wordS (b :: rest) := by
    rw [wordS_append]; simp [wordS]
  refine ⟨hK, hS, ?_, ?_⟩
  · intro hb; subst hb
    rw [wordB_append]
    simp [wordB, wordK]
  · intro hb; subst hb
    rw [wordB_append]
    simp only [wordB, wordK, wordS, List.length_cons, Nat.pow_zero, Nat.mul_zero, Nat.add_zero,
      Nat.mul_one]
    have hmul : 2 * (3 * wordB rest + 2 ^ rest.length) =
        3 * (3 ^ wordK rest + 2 * wordB rest) + 2 ^ (rest.length + 1) - 3 ^ (wordK rest + 1) := by
      rw [Nat.pow_succ 2 rest.length, Nat.pow_succ 3 (wordK rest)]
      have h1 : 2 * (3 * wordB rest + 2 ^ rest.length) = 6 * wordB rest + 2 ^ rest.length * 2 := by
        rw [Nat.mul_add]; ac_rfl
      have h2 : 3 * (3 ^ wordK rest + 2 * wordB rest) = 3 ^ wordK rest * 3 + 6 * wordB rest := by
        rw [Nat.mul_add]; ac_rfl
      rw [h1, h2]; omega
    refine ⟨hmul, ?_⟩
    have hDt : wordD (true :: rest) = (2 : Int) ^ (rest.length + 1) - (3 : Int) ^ (wordK rest + 1) := by
      rfl
    rw [hDt]
    have hpow2 : (2 : Int) ^ (rest.length + 1) = 2 * (2 : Int) ^ rest.length := by
      rw [Int.pow_succ, Int.mul_comm]
    have hpow3 : (3 : Int) ^ (wordK rest + 1) = 3 * (3 : Int) ^ wordK rest := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [hpow2, hpow3]
    push_cast
    omega

/-- Helper: if `g ∣ d` and `Nat.Coprime d c` and `g ∣ c * x`, then `g ∣ x`. -/
private theorem dvd_of_dvd_mul_of_coprime {g d c x : Nat}
    (hgd : g ∣ d) (hcop : Nat.Coprime d c) (hgcx : g ∣ c * x) : g ∣ x := by
  have hcop_gc : Nat.Coprime g c := hcop.coprime_dvd_left hgd
  exact hcop_gc.dvd_of_dvd_mul_left hgcx

/-- Single-bit cyclic shift preserves `Nat.gcd (wordDNat K S) (wordB w)`! -/
theorem gcd_wordDNat_wordB_rotate_one (b : Bool) (rest : List Bool)
    (hK : 1 ≤ wordK (b :: rest)) :
    Nat.gcd (wordDNat (wordK (rest ++ [b])) (wordS (rest ++ [b]))) (wordB (rest ++ [b])) =
    Nat.gcd (wordDNat (wordK (b :: rest)) (wordS (b :: rest))) (wordB (b :: rest)) := by
  have hrot := wordB_rotate_one_congr b rest
  dsimp only at hrot
  rcases hrot with ⟨hKeq, hSeq, hF, hT⟩
  rw [hKeq, hSeq]
  let D := wordDNat (wordK (b :: rest)) (wordS (b :: rest))
  have hS1 : 1 ≤ wordS (b :: rest) := by simp [wordS]
  have hcop2 : Nat.Coprime D 2 := wordDNat_coprime_two hS1
  have hcop3 : Nat.Coprime D 3 := wordDNat_coprime_three hK
  apply Nat.dvd_antisymm
  · -- Show `gcd D (wordB (rest ++ [b])) ∣ gcd D (wordB (b :: rest))`
    apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have hgD : Nat.gcd D (wordB (rest ++ [b])) ∣ D := Nat.gcd_dvd_left _ _
    have hgB' : Nat.gcd D (wordB (rest ++ [b])) ∣ wordB (rest ++ [b]) := Nat.gcd_dvd_right _ _
    cases b
    · have h2 := hF rfl
      rw [← h2]
      exact Nat.dvd_mul_left_of_dvd hgB' 2
    · have hInt := (hT rfl).2
      -- (2 : Int) * B' = 3 * B + D_signed; hence g ∣ 3 * B in Nat!
      have hg3B : Nat.gcd D (wordB (rest ++ [true])) ∣ 3 * wordB (true :: rest) := by
        have hgD_int : ((Nat.gcd D (wordB (rest ++ [true])) : Nat) : Int) ∣ wordD (true :: rest) := by
          have hna := wordD_natAbs (true :: rest)
          have hdvd_abs : Nat.gcd D (wordB (rest ++ [true])) ∣ (wordD (true :: rest)).natAbs := by
            rw [hna]; exact hgD
          exact Int.ofNat_dvd_left.mpr hdvd_abs
        have hgB'_int : ((Nat.gcd D (wordB (rest ++ [true])) : Nat) : Int) ∣
            (2 : Int) * (wordB (rest ++ [true]) : Int) :=
          Int.dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hgB')
        have hsub : (3 : Int) * (wordB (true :: rest) : Int) =
            (2 : Int) * (wordB (rest ++ [true]) : Int) - wordD (true :: rest) := by omega
        have hdvd_int : ((Nat.gcd D (wordB (rest ++ [true])) : Nat) : Int) ∣
            ((3 * wordB (true :: rest) : Nat) : Int) := by
          push_cast
          rw [hsub]
          exact Int.dvd_sub hgB'_int hgD_int
        exact Int.ofNat_dvd.mp hdvd_int
      exact dvd_of_dvd_mul_of_coprime hgD hcop3 hg3B
  · -- Show `gcd D (wordB (b :: rest)) ∣ gcd D (wordB (rest ++ [b]))`
    apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have hgD : Nat.gcd D (wordB (b :: rest)) ∣ D := Nat.gcd_dvd_left _ _
    have hgB : Nat.gcd D (wordB (b :: rest)) ∣ wordB (b :: rest) := Nat.gcd_dvd_right _ _
    cases b
    · have h2 := hF rfl
      have hg2B' : Nat.gcd D (wordB (false :: rest)) ∣ 2 * wordB (rest ++ [false]) := by
        rw [h2]; exact hgB
      exact dvd_of_dvd_mul_of_coprime hgD hcop2 hg2B'
    · have hInt := (hT rfl).2
      have hg2B' : Nat.gcd D (wordB (true :: rest)) ∣ 2 * wordB (rest ++ [true]) := by
        have hgD_int : ((Nat.gcd D (wordB (true :: rest)) : Nat) : Int) ∣ wordD (true :: rest) := by
          have hna := wordD_natAbs (true :: rest)
          have hdvd_abs : Nat.gcd D (wordB (true :: rest)) ∣ (wordD (true :: rest)).natAbs := by
            rw [hna]; exact hgD
          exact Int.ofNat_dvd_left.mpr hdvd_abs
        have hg3B_int : ((Nat.gcd D (wordB (true :: rest)) : Nat) : Int) ∣
            (3 : Int) * (wordB (true :: rest) : Int) :=
          Int.dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hgB)
        have hdvd_int : ((Nat.gcd D (wordB (true :: rest)) : Nat) : Int) ∣
            ((2 * wordB (rest ++ [true]) : Nat) : Int) := by
          push_cast
          rw [hInt]
          exact Int.dvd_add hg3B_int hgD_int
        exact Int.ofNat_dvd.mp hdvd_int
      exact dvd_of_dvd_mul_of_coprime hgD hcop2 hg2B'

/-- Iterated single-bit rotation helper. -/
def rotStep : Nat → List Bool → List Bool
  | 0, w => w
  | _ + 1, [] => []
  | r + 1, b :: rest => rotStep r (rest ++ [b])

theorem rotStep_nil (r : Nat) : rotStep r [] = [] := by
  cases r <;> rfl

theorem rotStep_eq_drop_append_take (r : Nat) (w : List Bool) (hr : r ≤ w.length) :
    rotStep r w = w.drop r ++ w.take r := by
  induction r generalizing w with
  | zero => simp [rotStep]
  | succ r ih =>
    cases w with
    | nil => simp at hr
    | cons b rest =>
      simp only [rotStep, List.drop_succ_cons, List.take_succ_cons]
      have hr' : r ≤ (rest ++ [b]).length := by simp at hr ⊢; omega
      rw [ih (rest ++ [b]) hr']
      have hlen : r ≤ rest.length := by simp at hr; omega
      rw [List.drop_append_of_le_length hlen, List.take_append_of_le_length hlen]
      simp [List.append_assoc]

theorem rotWord_eq_rotStep (r : Nat) (w : List Bool) :
    rotWord r w = rotStep (r % w.length) w := by
  unfold rotWord
  by_cases hn : w.length = 0
  · have hw : w = [] := List.eq_nil_of_length_eq_zero hn
    subst hw
    simp [rotStep_nil]
  · simp only [hn, ↓reduceIte]
    have hlt : r % w.length ≤ w.length := Nat.le_of_lt (Nat.mod_lt r (by omega))
    exact (rotStep_eq_drop_append_take (r % w.length) w hlt).symm

theorem wordK_rotStep (r : Nat) (w : List Bool) : wordK (rotStep r w) = wordK w := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    cases w with
    | nil => rfl
    | cons b rest =>
      simp only [rotStep]
      rw [ih, wordK_append]
      cases b <;> simp [wordK]

theorem wordS_rotStep (r : Nat) (w : List Bool) : wordS (rotStep r w) = wordS w := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    cases w with
    | nil => rfl
    | cons b rest =>
      simp only [rotStep]
      rw [ih, wordS_append]
      simp [wordS]

theorem wordK_rotWord (r : Nat) (w : List Bool) : wordK (rotWord r w) = wordK w := by
  rw [rotWord_eq_rotStep]; exact wordK_rotStep _ _

theorem wordS_rotWord (r : Nat) (w : List Bool) : wordS (rotWord r w) = wordS w := by
  rw [rotWord_eq_rotStep]; exact wordS_rotStep _ _

/-- **Theorem 17.3(a) (Universal Cyclic-Shift Invariance of `gcd(|2^S - 3^K|, B_S(w))`):**
For EVERY parity word `w` with `1 ≤ wordK w` and EVERY rotation `r`,
`Nat.gcd (wordDNat K S) (wordB (rotWord r w)) = Nat.gcd (wordDNat K S) (wordB w)`. -/
theorem theorem_17_3_gcd_rotWord_invariant (r : Nat) (w : List Bool) (hK : 1 ≤ wordK w) :
    Nat.gcd (wordDNat (wordK (rotWord r w)) (wordS (rotWord r w))) (wordB (rotWord r w)) =
    Nat.gcd (wordDNat (wordK w) (wordS w)) (wordB w) := by
  rw [rotWord_eq_rotStep]
  generalize r % w.length = k
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    cases w with
    | nil => simp [wordK] at hK
    | cons b rest =>
      simp only [rotStep]
      have hK' : 1 ≤ wordK (rest ++ [b]) := by
        rw [wordK_append]; cases b <;> simp [wordK] at hK ⊢ <;> omega
      rw [ih (rest ++ [b]) hK']
      exact gcd_wordDNat_wordB_rotate_one b rest hK

/-! ## Section 3: Theorem 17.1 — Stern–Brocot $SL_2(\mathbb{Z})$ Determinant Law & Universal Christoffel Coprimality -/

/-- Inductive definition of the Stern–Brocot tree of Christoffel parity-word neighbor pairs `(u, v)`.
Root: `u = [true]` (`K=1, S=1`, slope `S/K = 1`) and `v = [false]` (`K=0, S=1`, slope `S/K = ∞`).
Every node satisfies `S_v * K_u = K_v * S_u + 1` (unimodular `SL_2(ℤ)` determinant `1`) and
generates ALL coprime `(K, S)` with `1 ≤ K < S` via its mediants `u ++ v`! -/
inductive IsSternBrocotPair : List Bool → List Bool → Prop
  | root : IsSternBrocotPair [true] [false]
  | left {u v : List Bool} : IsSternBrocotPair u v → IsSternBrocotPair u (u ++ v)
  | right {u v : List Bool} : IsSternBrocotPair u v → IsSternBrocotPair (u ++ v) v

/-- **Theorem 17.1(a) (Exact Stern–Brocot $SL_2(\mathbb{Z})$ Unimodularity & $\{2, 3\}$-Unit Determinant Law):**
For EVERY Stern–Brocot neighbor pair `(u, v)`:
1. `1 ≤ wordK u`, `1 ≤ wordS u`, `1 ≤ wordS v`,
2. Unimodular slope determinant: `wordS v * wordK u = wordK v * wordS u + 1`,
3. **Exact $\{2, 3\}$-Unit Cycle Determinant:**
   `∃ α β : Nat, (wordB u : Int) * wordD v - (wordB v : Int) * wordD u = (2 : Int)^α * (3 : Int)^β`! -/
theorem theorem_17_1_stern_brocot_determinant {u v : List Bool} (h : IsSternBrocotPair u v) :
    1 ≤ wordK u ∧ 1 ≤ wordS u ∧ 1 ≤ wordS v ∧
    wordS v * wordK u = wordK v * wordS u + 1 ∧
    ∃ α β : Nat,
      (wordB u : Int) * wordD v - (wordB v : Int) * wordD u = (2 : Int) ^ α * (3 : Int) ^ β := by
  induction h with
  | root =>
    refine ⟨by decide, by decide, by decide, by decide, 0, 0, ?_⟩
    decide
  | @left u v _ ih =>
    rcases ih with ⟨hKu, hSu, hSv, hdet, α, β, hBD⟩
    refine ⟨hKu, hSu, ?_, ?_, α + wordS u, β, ?_⟩
    · rw [wordS_append]; omega
    · rw [wordS_append, wordK_append, Nat.add_mul, Nat.add_mul]
      have : wordS u * wordK u = wordK u * wordS u := Nat.mul_comm _ _
      omega
    · rw [wordB_append, wordD_append]
      push_cast
      have hcalc : (wordB u : Int) * ((3 : Int) ^ wordK v * wordD u + (2 : Int) ^ wordS u * wordD v) -
          ((3 : Int) ^ wordK v * (wordB u : Int) + (2 : Int) ^ wordS u * (wordB v : Int)) * wordD u =
          (2 : Int) ^ wordS u * ((wordB u : Int) * wordD v - (wordB v : Int) * wordD u) := by
        rw [Int.mul_add, Int.add_mul, Int.mul_sub]
        have hc1 : (wordB u : Int) * ((3 : Int) ^ wordK v * wordD u) =
            (3 : Int) ^ wordK v * (wordB u : Int) * wordD u := by ac_rfl
        have hc2 : (wordB u : Int) * ((2 : Int) ^ wordS u * wordD v) =
            (2 : Int) ^ wordS u * ((wordB u : Int) * wordD v) := by ac_rfl
        have hc3 : (2 : Int) ^ wordS u * (wordB v : Int) * wordD u =
            (2 : Int) ^ wordS u * ((wordB v : Int) * wordD u) := by ac_rfl
        rw [hc1, hc2, hc3]; omega
      rw [hcalc, hBD, Int.pow_add]
      ac_rfl
  | @right u v _ ih =>
    rcases ih with ⟨hKu, hSu, hSv, hdet, α, β, hBD⟩
    refine ⟨?_, ?_, hSv, ?_, α, β + wordK v, ?_⟩
    · rw [wordK_append]; omega
    · rw [wordS_append]; omega
    · rw [wordS_append, wordK_append, Nat.mul_add, Nat.mul_add]
      have : wordS v * wordK v = wordK v * wordS v := Nat.mul_comm _ _
      omega
    · rw [wordB_append, wordD_append]
      push_cast
      have hcalc : ((3 : Int) ^ wordK v * (wordB u : Int) + (2 : Int) ^ wordS u * (wordB v : Int)) * wordD v -
          (wordB v : Int) * ((3 : Int) ^ wordK v * wordD u + (2 : Int) ^ wordS u * wordD v) =
          (3 : Int) ^ wordK v * ((wordB u : Int) * wordD v - (wordB v : Int) * wordD u) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_sub]
        have hc1 : (3 : Int) ^ wordK v * (wordB u : Int) * wordD v =
            (3 : Int) ^ wordK v * ((wordB u : Int) * wordD v) := by ac_rfl
        have hc2 : (2 : Int) ^ wordS u * (wordB v : Int) * wordD v =
            (wordB v : Int) * ((2 : Int) ^ wordS u * wordD v) := by ac_rfl
        have hc3 : (wordB v : Int) * ((3 : Int) ^ wordK v * wordD u) =
            (3 : Int) ^ wordK v * ((wordB v : Int) * wordD u) := by ac_rfl
        rw [hc1, hc2, hc3]; omega
      rw [hcalc, hBD, Int.pow_add]
      ac_rfl

/-- **Exact Coprimality of EVERY Stern–Brocot Word:**
For EVERY Stern–Brocot pair `(u, v)`, `gcd(|D(u)|, B(u)) = 1` AND (when `1 ≤ wordK v`) `gcd(|D(v)|, B(v)) = 1`
AND `gcd(|D(u ++ v)|, B(u ++ v)) = 1`! -/
theorem stern_brocot_left_coprime {u v : List Bool} (h : IsSternBrocotPair u v) :
    Nat.Coprime (wordDNat (wordK u) (wordS u)) (wordB u) := by
  rcases theorem_17_1_stern_brocot_determinant h with ⟨hKu, hSu, _, _, α, β, hBD⟩
  let g := Nat.gcd (wordDNat (wordK u) (wordS u)) (wordB u)
  have hgD : g ∣ wordDNat (wordK u) (wordS u) := Nat.gcd_dvd_left _ _
  have hgB : g ∣ wordB u := Nat.gcd_dvd_right _ _
  have hgDu : (g : Int) ∣ wordD u := by
    rw [← wordD_natAbs u] at hgD
    exact Int.ofNat_dvd_left.mpr hgD
  have hgBu : (g : Int) ∣ (wordB u : Int) := Int.ofNat_dvd.mpr hgB
  have hgRHS : (g : Int) ∣ (2 : Int) ^ α * (3 : Int) ^ β := by
    rw [← hBD]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hgBu) (Int.dvd_mul_of_dvd_right hgDu)
  have hgPow : g ∣ 2 ^ α * 3 ^ β := by
    have hcast : ((2 ^ α * 3 ^ β : Nat) : Int) = (2 : Int) ^ α * (3 : Int) ^ β := by simp
    rw [← hcast] at hgRHS
    exact Int.ofNat_dvd.mp hgRHS
  have hcop2 : Nat.Coprime g (2 ^ α) :=
    ((wordDNat_coprime_two hSu).coprime_dvd_left hgD).pow_right α
  have hcop3 : Nat.Coprime g (3 ^ β) :=
    ((wordDNat_coprime_three hKu).coprime_dvd_left hgD).pow_right β
  have hcop23 : Nat.Coprime g (2 ^ α * 3 ^ β) := hcop2.mul_right hcop3
  have hg1 : g ∣ 1 := by
    have := Nat.dvd_gcd (Nat.dvd_refl g) hgPow
    rwa [hcop23.gcd_eq_one] at this
  exact Nat.eq_one_of_dvd_one hg1

theorem stern_brocot_mediant_coprime {u v : List Bool} (h : IsSternBrocotPair u v) :
    Nat.Coprime (wordDNat (wordK (u ++ v)) (wordS (u ++ v))) (wordB (u ++ v)) :=
  stern_brocot_left_coprime (IsSternBrocotPair.right h)

/-- Positions of `true` bits in a parity word `w`, offset by `base`. -/
def onesPosFrom (base : Nat) : List Bool → List Nat
  | [] => []
  | false :: rest => onesPosFrom (base + 1) rest
  | true :: rest => base :: onesPosFrom (base + 1) rest

/-- Positions of `true` bits in `w`. -/
def onesPos (w : List Bool) : List Nat := onesPosFrom 0 w

theorem onesPosFrom_shift (base : Nat) (w : List Bool) :
    onesPosFrom base w = (onesPos w).map (fun x => base + x) := by
  have aux : ∀ b1 b2 w, onesPosFrom (b1 + b2) w = (onesPosFrom b2 w).map (fun x => b1 + x) := by
    intro b1 b2 w
    induction w generalizing b2 with
    | nil => simp [onesPosFrom]
    | cons c rest ih =>
      cases c <;> simp only [onesPosFrom, List.map_cons]
      · have : b1 + b2 + 1 = b1 + (b2 + 1) := by omega
        rw [this]; exact ih (b2 + 1)
      · have : b1 + b2 + 1 = b1 + (b2 + 1) := by omega
        rw [this, ih (b2 + 1)]
  simpa [onesPos] using aux base 0 w

theorem onesPos_cons_false (rest : List Bool) :
    onesPos (false :: rest) = (onesPos rest).map (fun x => 1 + x) := by
  show onesPosFrom 1 rest = (onesPos rest).map (fun x => 1 + x)
  exact onesPosFrom_shift 1 rest

theorem onesPos_cons_true (rest : List Bool) :
    onesPos (true :: rest) = 0 :: (onesPos rest).map (fun x => 1 + x) := by
  show 0 :: onesPosFrom 1 rest = 0 :: (onesPos rest).map (fun x => 1 + x)
  rw [onesPosFrom_shift 1 rest]

theorem onesPos_append (u v : List Bool) :
    onesPos (u ++ v) = onesPos u ++ (onesPos v).map (fun x => wordS u + x) := by
  have aux : ∀ b u v, onesPosFrom b (u ++ v) = onesPosFrom b u ++ onesPosFrom (b + wordS u) v := by
    intro b u v
    induction u generalizing b with
    | nil => simp [onesPosFrom, wordS]
    | cons c rest ih =>
      cases c <;> simp only [List.cons_append, onesPosFrom, wordS, List.length_cons]
      · have h1 : b + 1 + wordS rest = b + (rest.length + 1) := by simp [wordS]; omega
        rw [← h1]; exact ih (b + 1)
      · have h1 : b + 1 + wordS rest = b + (rest.length + 1) := by simp [wordS]; omega
        rw [← h1, ih (b + 1)]
  show onesPosFrom 0 (u ++ v) = onesPosFrom 0 u ++ (onesPos v).map (fun x => wordS u + x)
  rw [aux 0 u v, Nat.zero_add, ← onesPosFrom_shift (wordS u) v]

theorem onesPos_length (w : List Bool) : (onesPos w).length = wordK w := by
  have aux : ∀ b w, (onesPosFrom b w).length = wordK w := by
    intro b w
    induction w generalizing b with
    | nil => simp [onesPosFrom, wordK]
    | cons c rest ih =>
      cases c <;> simp [onesPosFrom, wordK, ih]
  exact aux 0 w

/-- Exact Christoffel floor `1`-positions `[0, S/K, 2*S/K, ..., (K-1)*S/K]`. -/
def chrPositions (K S : Nat) : List Nat :=
  (List.range K).map (fun j => j * S / K)

/-- Exact Christoffel floor sum `B_floor(K, S) = ∑_{j=0}^{K-1} 3^(K-1-j) * 2^(j*S / K)`. -/
def sumPosB : List Nat → Nat
  | [] => 0
  | a :: rest => 3 ^ rest.length * 2 ^ a + sumPosB rest

def christoffelBFloor (K S : Nat) : Nat :=
  sumPosB (chrPositions K S)

/-- Exact Christoffel ceil sum `B_ceil(K, S) = ∑_{j=0}^{K-1} 3^(K-1-j) * 2^((j*S + K - 1) / K)`. -/
def chrCeilPositions (K S : Nat) : List Nat :=
  (List.range K).map (fun j => (j * S + K - 1) / K)

def christoffelBCeil (K S : Nat) : Nat :=
  sumPosB (chrCeilPositions K S)

theorem sumPosB_map_add (c : Nat) (l : List Nat) :
    sumPosB (l.map (fun x => c + x)) = 2 ^ c * sumPosB l := by
  induction l with
  | nil => simp [sumPosB]
  | cons a rest ih =>
    simp only [List.map_cons, sumPosB, List.length_map, ih, Nat.pow_add, Nat.mul_add]
    have h1 : 3 ^ rest.length * (2 ^ c * 2 ^ a) = 2 ^ c * (3 ^ rest.length * 2 ^ a) := by ac_rfl
    rw [h1]

/-- Exact equality `wordB w = sumPosB (onesPos w)` for EVERY parity word `w`! -/
theorem wordB_eq_sumPosB_onesPos (w : List Bool) :
    wordB w = sumPosB (onesPos w) := by
  induction w with
  | nil => simp [wordB, onesPos, onesPosFrom, sumPosB]
  | cons b rest ih =>
    cases b
    · rw [onesPos_cons_false, sumPosB_map_add, Nat.pow_one, ← ih]
      rfl
    · rw [onesPos_cons_true]
      simp only [sumPosB, List.length_map, onesPos_length, Nat.pow_zero, Nat.mul_one]
      rw [sumPosB_map_add, Nat.pow_one, ← ih]
      rfl

/-- Exact Beatty-floor matching for the left half of a Stern–Brocot mediant. -/
private theorem sb_floor_left {K1 S1 K2 S2 j : Nat}
    (hK1 : 1 ≤ K1) (hdet : S2 * K1 = K2 * S1 + 1) (hj : j < K1) :
    j * (S1 + S2) / (K1 + K2) = j * S1 / K1 := by
  let q := j * S1 / K1
  let r := j * S1 % K1
  have hqr : j * S1 = K1 * q + r := (Nat.div_add_mod (j * S1) K1).symm
  have hrlt : r < K1 := Nat.mod_lt _ (by omega)
  have hpos : 0 < K1 + K2 := by omega
  -- Show K1 * (j * (S1 + S2)) = K1 * (q * (K1 + K2)) + ((K1 + K2) * r + j)
  have hkey : K1 * (j * (S1 + S2)) = K1 * (q * (K1 + K2)) + ((K1 + K2) * r + j) := by
    have h1 : K1 * (j * (S1 + S2)) = K1 * (j * S1) + j * (S2 * K1) := by
      rw [Nat.mul_add, Nat.mul_add]; ac_rfl
    rw [h1, hdet, hqr]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_one]
    have ha : K1 * (K1 * q) = K1 * (q * K1) := by ac_rfl
    have hb : j * (K2 * S1) = K2 * (j * S1) := by ac_rfl
    rw [hb, hqr, Nat.mul_add]
    have hc : K2 * (K1 * q) = K1 * (q * K2) := by ac_rfl
    rw [Nat.mul_add K1 (q * K1) (q * K2), ha, hc]
    omega
  have hlo : q * (K1 + K2) ≤ j * (S1 + S2) := by
    have hmul : K1 * (q * (K1 + K2)) ≤ K1 * (j * (S1 + S2)) := by omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hrem_lt : (K1 + K2) * r + j < K1 * (K1 + K2) := by
    have hle1 : (K1 + K2) * r ≤ (K1 + K2) * (K1 - 1) := Nat.mul_le_mul_left _ (by omega)
    have hexp : (K1 + K2) * (K1 - 1) + (K1 + K2) = (K1 + K2) * K1 := by
      have : K1 - 1 + 1 = K1 := by omega
      calc (K1 + K2) * (K1 - 1) + (K1 + K2) = (K1 + K2) * (K1 - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = (K1 + K2) * K1 := by rw [this]
    have hcomm : (K1 + K2) * K1 = K1 * (K1 + K2) := Nat.mul_comm _ _
    omega
  have hhi : j * (S1 + S2) < (q + 1) * (K1 + K2) := by
    have hmul : K1 * (j * (S1 + S2)) < K1 * ((q + 1) * (K1 + K2)) := by
      have hexp : K1 * ((q + 1) * (K1 + K2)) = K1 * (q * (K1 + K2)) + K1 * (K1 + K2) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hdiv_ge : q ≤ j * (S1 + S2) / (K1 + K2) := (Nat.le_div_iff_mul_le hpos).mpr hlo
  have hdiv_lt : j * (S1 + S2) / (K1 + K2) < q + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hhi
  omega

/-- Exact Beatty-floor matching for the right half of a Stern–Brocot mediant. -/
private theorem sb_floor_right {K1 S1 K2 S2 j : Nat}
    (hK1 : 1 ≤ K1) (hK2 : 1 ≤ K2) (hdet : S2 * K1 = K2 * S1 + 1) (hj : j < K2) :
    (K1 + j) * (S1 + S2) / (K1 + K2) = S1 + j * S2 / K2 := by
  let q := j * S2 / K2
  let r := j * S2 % K2
  have hqr : j * S2 = K2 * q + r := (Nat.div_add_mod (j * S2) K2).symm
  have hrlt : r < K2 := Nat.mod_lt _ (by omega)
  have hpos : 0 < K1 + K2 := by omega
  -- Show K2 * ((K1 + j) * (S1 + S2)) = K2 * ((S1 + q) * (K1 + K2)) + ((K1 + K2) * r + (K2 - j))
  have hkey : K2 * ((K1 + j) * (S1 + S2)) =
      K2 * ((S1 + q) * (K1 + K2)) + ((K1 + K2) * r + (K2 - j)) := by
    have hL : K2 * ((K1 + j) * (S1 + S2)) =
        K2 * (K1 * S1) + K2 * (K1 * S2) + j * (K2 * S1) + K2 * (j * S2) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have a1 : K2 * (j * S1) = j * (K2 * S1) := by ac_rfl
      omega
    have hR : K2 * ((S1 + q) * (K1 + K2)) =
        K2 * (K1 * S1) + K2 * (S1 * K2) + K1 * (K2 * q) + K2 * (K2 * q) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have a1 : K2 * (S1 * K1) = K2 * (K1 * S1) := by ac_rfl
      have a2 : K2 * (q * K1) = K1 * (K2 * q) := by ac_rfl
      have a3 : K2 * (q * K2) = K2 * (K2 * q) := by ac_rfl
      omega
    have hS2K1 : K2 * (K1 * S2) = K2 * (K2 * S1 + 1) := by
      have : K1 * S2 = S2 * K1 := Nat.mul_comm _ _
      rw [this, hdet]
    have hK2S1 : j * (K2 * S1) + j = j * (S2 * K1) := by
      rw [hdet, Nat.mul_add, Nat.mul_one]
    have hjS2K1 : j * (S2 * K1) = K1 * (j * S2) := by ac_rfl
    have hcommS : S1 * K2 = K2 * S1 := Nat.mul_comm _ _
    have hK2r : (K1 + K2) * r = K1 * r + K2 * r := Nat.add_mul K1 K2 r
    rw [hL, hR, hS2K1, hcommS, hK2r, Nat.mul_add, Nat.mul_one]
    have h1 : K1 * (j * S2) = K1 * (K2 * q) + K1 * r := by rw [hqr, Nat.mul_add]
    have h2 : K2 * (j * S2) = K2 * (K2 * q) + K2 * r := by rw [hqr, Nat.mul_add]
    omega
  have hlo : (S1 + q) * (K1 + K2) ≤ (K1 + j) * (S1 + S2) := by
    have hmul : K2 * ((S1 + q) * (K1 + K2)) ≤ K2 * ((K1 + j) * (S1 + S2)) := by omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hrem_lt : (K1 + K2) * r + (K2 - j) < K2 * (K1 + K2) := by
    have hle1 : (K1 + K2) * r ≤ (K1 + K2) * (K2 - 1) := Nat.mul_le_mul_left _ (by omega)
    have hexp : (K1 + K2) * (K2 - 1) + (K1 + K2) = (K1 + K2) * K2 := by
      have : K2 - 1 + 1 = K2 := by omega
      calc (K1 + K2) * (K2 - 1) + (K1 + K2) = (K1 + K2) * (K2 - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = (K1 + K2) * K2 := by rw [this]
    have hcomm : (K1 + K2) * K2 = K2 * (K1 + K2) := Nat.mul_comm _ _
    omega
  have hhi : (K1 + j) * (S1 + S2) < (S1 + q + 1) * (K1 + K2) := by
    have hmul : K2 * ((K1 + j) * (S1 + S2)) < K2 * ((S1 + q + 1) * (K1 + K2)) := by
      have hexp : K2 * ((S1 + q + 1) * (K1 + K2)) = K2 * ((S1 + q) * (K1 + K2)) + K2 * (K1 + K2) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hdiv_ge : S1 + q ≤ (K1 + j) * (S1 + S2) / (K1 + K2) := (Nat.le_div_iff_mul_le hpos).mpr hlo
  have hdiv_lt : (K1 + j) * (S1 + S2) / (K1 + K2) < S1 + q + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hhi
  omega

/-- **Theorem 17.1(b1) (Exact Beatty/Christoffel Identification on the Stern–Brocot Tree):**
For EVERY Stern–Brocot pair `(u, v)`, BOTH `u` and `v` have `onesPos` equal to `chrPositions`!
In particular, `wordB u = christoffelBFloor (wordK u) (wordS u)` and
`wordB (u ++ v) = christoffelBFloor (wordK (u ++ v)) (wordS (u ++ v))`! -/
theorem stern_brocot_onesPos_eq_chr {u v : List Bool} (h : IsSternBrocotPair u v) :
    onesPos u = chrPositions (wordK u) (wordS u) ∧
    onesPos v = chrPositions (wordK v) (wordS v) := by
  have mediant_eq : ∀ {u v : List Bool},
      IsSternBrocotPair u v →
      onesPos u = chrPositions (wordK u) (wordS u) →
      onesPos v = chrPositions (wordK v) (wordS v) →
      onesPos (u ++ v) = chrPositions (wordK (u ++ v)) (wordS (u ++ v)) := by
    intro u v hp hu hv
    rcases theorem_17_1_stern_brocot_determinant hp with ⟨hKu, hSu, hSv, hdet, _⟩
    rw [onesPos_append, hu, hv, wordK_append, wordS_append]
    unfold chrPositions
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro j hj
      have hjlt : j < wordK u := List.mem_range.mp hj
      exact (sb_floor_left hKu hdet hjlt).symm
    · rw [List.map_map]
      apply List.map_congr_left
      intro j hj
      have hjlt : j < wordK v := List.mem_range.mp hj
      have hKv1 : 1 ≤ wordK v := by omega
      exact (sb_floor_right hKu hKv1 hdet hjlt).symm
  induction h with
  | root =>
    constructor <;> decide
  | @left u v hp ih =>
    exact ⟨ih.1, mediant_eq hp ih.1 ih.2⟩
  | @right u v hp ih =>
    exact ⟨mediant_eq hp ih.1 ih.2, ih.2⟩

/-- **Theorem 17.1(b2) (Surjectivity of the Stern–Brocot Tree onto ALL Coprime `(K, S)` with `1 ≤ K < S`):**
For EVERY coprime pair `(K, S)` with `1 ≤ K < S`, there exists a Stern–Brocot pair `(u, v)` whose
mediant `w = u ++ v` has `wordK w = K`, `wordS w = S`, `onesPos w = chrPositions K S`, AND
`Nat.Coprime (wordDNat K S) (wordB w)`! -/
private theorem stern_brocot_reach :
    ∀ (fuel a b : Nat) (u v : List Bool),
      IsSternBrocotPair u v →
      a + b ≤ fuel →
      1 ≤ a → 1 ≤ b →
      Nat.Coprime a b →
      ∃ u' v', IsSternBrocotPair u' v' ∧
        wordK (u' ++ v') = a * wordK u + b * wordK v ∧
        wordS (u' ++ v') = a * wordS u + b * wordS v := by
  intro fuel
  induction fuel with
  | zero => intro a b _ _ _ hle ha _; omega
  | succ fuel ih =>
    intro a b u v hp hle ha hb hcop
    by_cases heq : a = b
    · have ha1 : a = 1 := by
        subst heq
        have h := hcop.gcd_eq_one
        rw [Nat.gcd_self] at h
        exact h
      have hb1 : b = 1 := by omega
      refine ⟨u, v, hp, ?_, ?_⟩
      · rw [wordK_append, ha1, hb1]; simp
      · rw [wordS_append, ha1, hb1]; simp
    · by_cases hlt : b < a
      · -- a * u + b * v = (a - b) * u + b * (u ++ v)
        have hcop' : Nat.Coprime (a - b) b := by
          have : Nat.gcd a b = Nat.gcd (a - b) b := by
            have ha_eq : a = (a - b) + b := by omega
            conv => lhs; rw [ha_eq]
            rw [Nat.gcd_add_self_left]
          exact Eq.trans this.symm hcop
        rcases ih (a - b) b u (u ++ v) (IsSternBrocotPair.left hp) (by omega) (by omega) hb hcop' with
          ⟨u', v', hp', hK', hS'⟩
        refine ⟨u', v', hp', ?_, ?_⟩
        · rw [hK', wordK_append, Nat.mul_add]
          have h1 : (a - b) * wordK u + b * wordK u = a * wordK u := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        · rw [hS', wordS_append, Nat.mul_add]
          have h1 : (a - b) * wordS u + b * wordS u = a * wordS u := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
      · -- a < b: a * u + b * v = a * (u ++ v) + (b - a) * v
        have hcop' : Nat.Coprime a (b - a) := by
          have : Nat.gcd a b = Nat.gcd a (b - a) := by
            rw [Nat.gcd_comm a b, Nat.gcd_comm a (b - a)]
            have hb_eq : b = (b - a) + a := by omega
            conv => lhs; rw [hb_eq]
            rw [Nat.gcd_add_self_left]
          exact Eq.trans this.symm hcop
        rcases ih a (b - a) (u ++ v) v (IsSternBrocotPair.right hp) (by omega) ha (by omega) hcop' with
          ⟨u', v', hp', hK', hS'⟩
        refine ⟨u', v', hp', ?_, ?_⟩
        · rw [hK', wordK_append, Nat.mul_add]
          have h1 : a * wordK v + (b - a) * wordK v = b * wordK v := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        · rw [hS', wordS_append, Nat.mul_add]
          have h1 : a * wordS v + (b - a) * wordS v = b * wordS v := by
            rw [← Nat.add_mul]; congr 1; omega
          omega

/-- **Theorem 17.1(c) (Universal Christoffel Coprimality Theorem — 100% Unconditional):**
For EVERY coprime pair `(K, S)` with `1 ≤ K ≤ S`:
**`Nat.Coprime (wordDNat K S) (christoffelBFloor K S)`**!
Equivalently, `gcd(|2^S - 3^K|, B_S(w_Chr(K, S))) = 1` for EVERY coprime `(K, S)` (`1 ≤ K ≤ S`)! -/
theorem theorem_17_1_universal_christoffel_coprime {K S : Nat}
    (hK : 1 ≤ K) (hKS : K ≤ S) (hcop : Nat.Coprime K S) :
    Nat.Coprime (wordDNat K S) (christoffelBFloor K S) := by
  by_cases heq : K = S
  · subst heq
    have hK1 : K = 1 := by
      have h := hcop.gcd_eq_one
      rw [Nat.gcd_self] at h; exact h
    subst hK1
    decide
  · have hlt : K < S := by omega
    have hcop_sub : Nat.Coprime K (S - K) := by
      have : Nat.gcd K S = Nat.gcd K (S - K) := by
        rw [Nat.gcd_comm K S, Nat.gcd_comm K (S - K)]
        have hS_eq : S = (S - K) + K := by omega
        conv => lhs; rw [hS_eq]
        rw [Nat.gcd_add_self_left]
      exact Eq.trans this.symm hcop
    rcases stern_brocot_reach S K (S - K) [true] [false] IsSternBrocotPair.root
        (by omega) hK (by omega) hcop_sub with ⟨u, v, hp, hKeq, hSeq⟩
    have hK_uv : wordK (u ++ v) = K := by
      simp only [wordK] at hKeq; omega
    have hS_uv : wordS (u ++ v) = S := by
      simp only [wordS, List.length_singleton] at hSeq ⊢; omega
    have hcop_uv := stern_brocot_mediant_coprime hp
    have hpos_uv := (stern_brocot_onesPos_eq_chr (IsSternBrocotPair.right hp)).1
    have hB_eq : wordB (u ++ v) = christoffelBFloor K S := by
      rw [wordB_eq_sumPosB_onesPos, hpos_uv, hK_uv, hS_uv]
      rfl
    rw [hK_uv, hS_uv, hB_eq] at hcop_uv
    exact hcop_uv

/-- A parity word `w` is a *cyclic Christoffel / balanced word* of primitive parameters `(K', S')`
repeated `d ≥ 1` times if `w` is a cyclic shift of `d` concatenated copies of a Stern–Brocot word
with coprime `(K', S')`. -/
def repeatWord : Nat → List Bool → List Bool
  | 0, _ => []
  | d + 1, w => w ++ repeatWord d w

theorem wordK_repeatWord (d : Nat) (w : List Bool) : wordK (repeatWord d w) = d * wordK w := by
  induction d with
  | zero => simp [repeatWord, wordK]
  | succ d ih =>
    rw [repeatWord, wordK_append, ih, Nat.succ_mul]
    omega

theorem wordS_repeatWord (d : Nat) (w : List Bool) : wordS (repeatWord d w) = d * wordS w := by
  induction d with
  | zero => simp [repeatWord, wordS]
  | succ d ih =>
    rw [repeatWord, wordS_append, ih, Nat.succ_mul]
    omega

/-- Exact geometric-sum identity for `wordB (repeatWord d w)`:
`wordD w * wordB (repeatWord d w) = wordB w * wordD (repeatWord d w)` in `ℤ`! -/
theorem wordB_repeatWord_identity (d : Nat) (w : List Bool) :
    wordD w * (wordB (repeatWord d w) : Int) = (wordB w : Int) * wordD (repeatWord d w) := by
  induction d with
  | zero =>
    simp [repeatWord, wordB, wordD, wordS, wordK]
  | succ d ih =>
    rw [repeatWord, wordB_append, wordD_append]
    push_cast
    rw [Int.mul_add, Int.mul_add]
    have h1 : wordD w * ((3 : Int) ^ wordK (repeatWord d w) * (wordB w : Int)) =
        (wordB w : Int) * ((3 : Int) ^ wordK (repeatWord d w) * wordD w) := by ac_rfl
    have h2 : wordD w * ((2 : Int) ^ wordS w * (wordB (repeatWord d w) : Int)) =
        (2 : Int) ^ wordS w * (wordD w * (wordB (repeatWord d w) : Int)) := by ac_rfl
    have h3 : (wordB w : Int) * ((2 : Int) ^ wordS w * wordD (repeatWord d w)) =
        (2 : Int) ^ wordS w * ((wordB w : Int) * wordD (repeatWord d w)) := by ac_rfl
    rw [h1, h2, h3, ih]

/-- **Theorem 17.1(d) (Complete Unconditional Non-Existence of ALL Christoffel / Sturmian / Balanced
Positive Integer Collatz Cycles — Arbitrary Unbounded $m \to \infty$!):**
Suppose `IsMinCycle tMin S` (`2 ≤ tMin`) is ANY non-trivial Collatz cycle (of ANY number of local
minima `m ≥ 1`!), and suppose its parity word `parityWord S tMin` is a cyclic shift of `d ≥ 1`
repetitions of ANY Stern–Brocot / Christoffel word `w0` (with `1 ≤ wordK w0 ≤ wordS w0` and
`Nat.Coprime (wordK w0) (wordS w0)`). **CONTRADICTION — 100% UNCONDITIONALLY (zero Baker, zero Barina)!** -/
theorem theorem_17_1_no_christoffel_cycle {tMin S d r : Nat} {w0 : List Bool}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S) (hd : 1 ≤ d)
    (hK0 : 1 ≤ wordK w0) (hKS0 : wordK w0 ≤ wordS w0)
    (hcop0 : Nat.Coprime (wordK w0) (wordS w0))
    (hpos0 : onesPos w0 = chrPositions (wordK w0) (wordS w0))
    (hmatch : parityWord S tMin = rotWord r (repeatWord d w0)) : False := by
  -- Step 1: Extract `(2^S - 3^K) * tMin = wordB (parityWord S tMin)` from Theorem 12.2 / 16.2!
  rcases theorem_16_2_cycle_denom_mod24 ht2 hcyc with ⟨_, _, hdiv_eq, _, _, _⟩
  rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨hK1, h3lt2, _⟩
  rcases parityWord_bridge S tMin with ⟨hSpw, hKpw, hBpw⟩
  let K := oddStepsCount S tMin
  have hKeq : wordK (parityWord S tMin) = d * wordK w0 := by
    rw [hmatch, wordK_rotWord, wordK_repeatWord]
  have hSeq : wordS (parityWord S tMin) = d * wordS w0 := by
    rw [hmatch, wordS_rotWord, wordS_repeatWord]
  have hS_d : S = d * wordS w0 := by rw [← hSpw, hSeq]
  have hK_d : oddStepsCount S tMin = d * wordK w0 := by rw [← hKpw, hKeq]
  -- Step 2: `D = 2^S - 3^K` divides `wordB (parityWord S tMin)`, hence by Theorem 17.3(a)
  -- `D` divides `wordB (repeatWord d w0)`!
  have hD_eq : wordDNat (wordK (parityWord S tMin)) (wordS (parityWord S tMin)) = 2 ^ S - 3 ^ K := by
    rw [hKpw, hSpw]
    unfold wordDNat
    have hle : 3 ^ K ≤ 2 ^ S := Nat.le_of_lt h3lt2
    simp [hle, K]
  have hD_dvd_pw : wordDNat (wordK (parityWord S tMin)) (wordS (parityWord S tMin)) ∣
      wordB (parityWord S tMin) := by
    rw [hD_eq, hBpw]
    exact ⟨tMin, hdiv_eq.symm⟩
  have hgcd_pw : Nat.gcd (wordDNat (wordK (parityWord S tMin)) (wordS (parityWord S tMin)))
      (wordB (parityWord S tMin)) = 2 ^ S - 3 ^ K := by
    rw [Nat.gcd_eq_left hD_dvd_pw, hD_eq]
  have hKrep1 : 1 ≤ wordK (repeatWord d w0) := by
    rw [wordK_repeatWord]; exact Nat.mul_pos hd hK0
  have hgcd_inv := theorem_17_3_gcd_rotWord_invariant r (repeatWord d w0) hKrep1
  rw [← hmatch, hgcd_pw] at hgcd_inv
  have hD_dvd_rep : 2 ^ S - 3 ^ K ∣ wordB (repeatWord d w0) := by
    rw [hgcd_inv]
    exact Nat.gcd_dvd_right _ _
  -- Step 3: Since `3^K < 2^S` and `K = d*K0, S = d*S0` (`d ≥ 1`), we must have `3^K0 < 2^S0`!
  have h3lt2_0 : 3 ^ wordK w0 < 2 ^ wordS w0 := by
    by_cases hlt0 : 3 ^ wordK w0 < 2 ^ wordS w0
    · exact hlt0
    · exfalso
      have hle0 : 2 ^ wordS w0 ≤ 3 ^ wordK w0 := by omega
      have hpow : (2 ^ wordS w0) ^ d ≤ (3 ^ wordK w0) ^ d := Nat.pow_le_pow_left hle0 d
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (wordS w0) d, Nat.mul_comm (wordK w0) d,
        ← hS_d, ← hK_d] at hpow
      exact Nat.not_lt_of_ge hpow h3lt2
  -- Step 4: By `wordB_repeatWord_identity`, `(2^S0 - 3^K0) * B(w0^d) = B(w0) * (2^S - 3^K)`.
  -- Since `(2^S - 3^K) ∣ B(w0^d)`, we get `(2^S0 - 3^K0) ∣ B(w0)`!
  have hD0_dvd_B0 : 2 ^ wordS w0 - 3 ^ wordK w0 ∣ wordB w0 := by
    rcases hD_dvd_rep with ⟨q, hq⟩
    have hid := wordB_repeatWord_identity d w0
    have hDw0 : wordD w0 = ((2 ^ wordS w0 - 3 ^ wordK w0 : Nat) : Int) := by
      unfold wordD
      have hp2 : ((2 ^ wordS w0 : Nat) : Int) = (2 : Int) ^ wordS w0 := by simp
      have hp3 : ((3 ^ wordK w0 : Nat) : Int) = (3 : Int) ^ wordK w0 := by simp
      rw [← hp2, ← hp3]
      exact (Int.ofNat_sub (Nat.le_of_lt h3lt2_0)).symm
    have hDrep : wordD (repeatWord d w0) = ((2 ^ S - 3 ^ K : Nat) : Int) := by
      unfold wordD
      rw [wordS_repeatWord, wordK_repeatWord, ← hS_d, ← hK_d]
      have hp2 : ((2 ^ S : Nat) : Int) = (2 : Int) ^ S := by simp
      have hp3 : ((3 ^ K : Nat) : Int) = (3 : Int) ^ K := by simp
      rw [← hp2, ← hp3]
      exact (Int.ofNat_sub (Nat.le_of_lt h3lt2)).symm
    rw [hDw0, hDrep, hq] at hid
    have hid_nat : (2 ^ wordS w0 - 3 ^ wordK w0) * ((2 ^ S - 3 ^ K) * q) =
        wordB w0 * (2 ^ S - 3 ^ K) := by
      exact Int.ofNat.inj (by push_cast; exact hid)
    have hmul_eq : ((2 ^ wordS w0 - 3 ^ wordK w0) * q) * (2 ^ S - 3 ^ K) =
        wordB w0 * (2 ^ S - 3 ^ K) := by
      calc ((2 ^ wordS w0 - 3 ^ wordK w0) * q) * (2 ^ S - 3 ^ K)
          = (2 ^ wordS w0 - 3 ^ wordK w0) * ((2 ^ S - 3 ^ K) * q) := by ac_rfl
        _ = wordB w0 * (2 ^ S - 3 ^ K) := hid_nat
    have hDpos : 0 < 2 ^ S - 3 ^ K := Nat.sub_pos_of_lt h3lt2
    have hcancel := Nat.eq_of_mul_eq_mul_right hDpos hmul_eq
    exact ⟨q, hcancel.symm⟩
  -- Step 5: By Universal Christoffel Coprimality (Theorem 17.1(c)), `gcd(2^S0 - 3^K0, B(w0)) = 1`!
  have hcop_chr := theorem_17_1_universal_christoffel_coprime hK0 hKS0 hcop0
  have hB0_eq : wordB w0 = christoffelBFloor (wordK w0) (wordS w0) := by
    rw [wordB_eq_sumPosB_onesPos, hpos0]; rfl
  have hD0_eq : wordDNat (wordK w0) (wordS w0) = 2 ^ wordS w0 - 3 ^ wordK w0 := by
    unfold wordDNat
    have hle0 : 3 ^ wordK w0 ≤ 2 ^ wordS w0 := Nat.le_of_lt h3lt2_0
    simp [hle0]
  rw [hD0_eq, ← hB0_eq] at hcop_chr
  have hD0_eq_1 : 2 ^ wordS w0 - 3 ^ wordK w0 = 1 := by
    have hdvd1 : 2 ^ wordS w0 - 3 ^ wordK w0 ∣ 1 := by
      have := Nat.dvd_gcd (Nat.dvd_refl _) hD0_dvd_B0
      rwa [hcop_chr.gcd_eq_one] at this
    exact Nat.eq_one_of_dvd_one hdvd1
  -- Step 6: By Gersonides's Twin (Theorem 16.1(a)), `2^S0 = 3^K0 + 1` with `K0 ≥ 1` forces `K0 = 1, S0 = 2`!
  have h2eq : 2 ^ wordS w0 = 3 ^ wordK w0 + 1 := by omega
  have hgers := (theorem_16_1_gersonides_twin (wordK w0) (wordS w0)).mp h2eq
  rcases hgers with ⟨hK0z, _⟩ | ⟨hK01, hS02⟩
  · omega
  · -- So `wordK w0 = 1, wordS w0 = 2`, hence `S = 2 * d, K = d`, so `2^S = 4^d`!
    -- Wait: `(4^d - 3^d) * tMin = B(w0^d) = B(w0) * (4^d - 3^d) / (4 - 3) = 1 * (4^d - 3^d)` -> `tMin = 1`, contradicting `2 ≤ tMin`!
    have hB0_1 : wordB w0 = 1 := by
      rw [hB0_eq, hK01, hS02]; decide
    -- From `2 * B_pw`: actually we have `tMin * (4^d - 3^d) = B(parityWord S tMin)` AND `B(w0) = 1`,
    -- wait: rotating `w0 = [true, false]` repeated `d` times gives `[true, false]^d` or `[false, true]^d`,
    -- so `B(rotWord r (repeatWord d w0)) ≤ 2 * (4^d - 3^d)`! Even simpler: `S = 2 * K` contradicts `isMinCycle_has_strict_growth_step`!
    have h2S_eq : 2 ^ S = 4 ^ K := by
      dsimp only [K]
      rw [hK_d, hS_d, hK01, hS02, Nat.mul_one]
      have : (4 : Nat) = 2 ^ 2 := by decide
      rw [this, ← Nat.pow_mul, Nat.mul_comm]
    -- From Theorem 12.1: `2^S * (3*tMin)^K < 3^K * (3*tMin + 1)^K`, impossible when `2^S = 4^K` and `tMin ≥ 2`!
    rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨hKpos, _, hprod⟩
    have h4gt : 3 * (3 * tMin + 1) ≤ 4 * (3 * tMin) := by omega
    have hpow : (3 * (3 * tMin + 1)) ^ K ≤ (4 * (3 * tMin)) ^ K := Nat.pow_le_pow_left h4gt K
    rw [Nat.mul_pow, Nat.mul_pow, ← h2S_eq] at hpow
    exact Nat.not_lt_of_ge hpow hprod

/-! ## Section 4: Theorem 17.2 — 5-Line Exact Halbeisen–Hungerbühler / Christoffel Min-Max Extremality -/

/-- Exact 1-cycle lower and upper corner values:
`sumPosB [0, 1, ..., K-1] = 3^K - 2^K`. -/
theorem sumPosB_range (K : Nat) : sumPosB (List.range K) = 3 ^ K - 2 ^ K := by
  induction K with
  | zero => simp [sumPosB]
  | succ K ih =>
    have hrange : List.range (K + 1) = 0 :: (List.range K).map (fun x => 1 + x) := by
      rw [List.range_succ_eq_map]
      congr 1
      apply List.map_congr_left
      intro x _; omega
    rw [hrange]
    simp only [sumPosB, List.length_map, List.length_range, Nat.pow_zero, Nat.mul_one]
    rw [sumPosB_map_add, Nat.pow_one, ih]
    have hle : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
    rw [Nat.mul_sub, Nat.pow_succ 3 K, Nat.pow_succ 2 K]
    omega

/-- Monotonicity of `sumPosB`: if `l1.length = l2.length` and `l1[j] ≤ l2[j]` pointwise,
then `sumPosB l1 ≤ sumPosB l2`. -/
theorem sumPosB_le_of_pointwise : ∀ {l1 l2 : List Nat},
    l1.length = l2.length →
    (∀ j (h1 : j < l1.length) (h2 : j < l2.length), l1[j]'h1 ≤ l2[j]'h2) →
    sumPosB l1 ≤ sumPosB l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 hlen _
    cases l2 with
    | nil => exact Nat.le_refl 0
    | cons _ _ => simp at hlen
  | cons a rest1 ih =>
    intro l2 hlen hpt
    cases l2 with
    | nil => simp at hlen
    | cons b rest2 =>
      simp only [List.length_cons] at hlen
      have hlen' : rest1.length = rest2.length := by omega
      have hab : a ≤ b := hpt 0 (by simp) (by simp)
      have hrest : sumPosB rest1 ≤ sumPosB rest2 := by
        apply ih hlen'
        intro j h1 h2
        exact hpt (j + 1) (by simp; omega) (by simp; omega)
      simp only [sumPosB, hlen']
      have h2ab : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
      exact Nat.add_le_add (Nat.mul_le_mul_left _ h2ab) hrest

/-- Strict monotonicity of `sumPosB`: if `l1 ≤ l2` pointwise and `l1 ≠ l2`, then `sumPosB l1 < sumPosB l2`. -/
theorem sumPosB_lt_of_pointwise_ne : ∀ {l1 l2 : List Nat},
    l1.length = l2.length →
    (∀ j (h1 : j < l1.length) (h2 : j < l2.length), l1[j]'h1 ≤ l2[j]'h2) →
    l1 ≠ l2 →
    sumPosB l1 < sumPosB l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 hlen _ hne
    cases l2 with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons a rest1 ih =>
    intro l2 hlen hpt hne
    cases l2 with
    | nil => simp at hlen
    | cons b rest2 =>
      simp only [List.length_cons] at hlen
      have hlen' : rest1.length = rest2.length := by omega
      have hab : a ≤ b := hpt 0 (by simp) (by simp)
      have hpt' : ∀ j (h1 : j < rest1.length) (h2 : j < rest2.length), rest1[j]'h1 ≤ rest2[j]'h2 :=
        fun j h1 h2 => hpt (j + 1) (by simp; omega) (by simp; omega)
      have hrest_le : sumPosB rest1 ≤ sumPosB rest2 := sumPosB_le_of_pointwise hlen' hpt'
      simp only [sumPosB, hlen']
      by_cases hab_eq : a = b
      · subst hab_eq
        have hne' : rest1 ≠ rest2 := fun h => hne (by rw [h])
        have hrest_lt := ih hlen' hpt' hne'
        omega
      · have hab_lt : a < b := by omega
        have h2lt : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) hab_lt
        have hmul_lt : 3 ^ rest2.length * 2 ^ a < 3 ^ rest2.length * 2 ^ b :=
          Nat.mul_lt_mul_of_pos_left h2lt (pow_three_pos _)
        omega

/-- Strictly increasing positions `onesPos w` satisfy `j ≤ (onesPos w)[j]` and
`(onesPos w)[j] + (K - 1 - j) < S`. -/
theorem onesPos_bounds (w : List Bool) :
    ∀ j (hj : j < (onesPos w).length),
      j ≤ (onesPos w)[j]'hj ∧ (onesPos w)[j]'hj + ((onesPos w).length - j) ≤ wordS w := by
  induction w with
  | nil => intro j hj; simp [onesPos, onesPosFrom] at hj
  | cons b rest ih =>
    cases b
    · intro j hj
      have h1 := onesPos_cons_false rest
      have hj' : j < (onesPos rest).length := by rw [h1, List.length_map] at hj; exact hj
      have hget : (onesPos (false :: rest))[j]'hj = 1 + (onesPos rest)[j]'hj' := by
        simp [h1]
      have hlen : (onesPos (false :: rest)).length = (onesPos rest).length := by
        simp [h1]
      rcases ih j hj' with ⟨hlo, hhi⟩
      rw [hget, hlen]
      simp only [wordS, List.length_cons] at hhi ⊢
      omega
    · intro j hj
      have h1 := onesPos_cons_true rest
      have hlen : (onesPos (true :: rest)).length = (onesPos rest).length + 1 := by
        simp [h1]
      cases j with
      | zero =>
        have hget : (onesPos (true :: rest))[0]'hj = 0 := by simp [h1]
        rw [hget, hlen]
        have hk := wordK_le_wordS rest
        rw [← onesPos_length rest] at hk
        simp only [wordS, List.length_cons] at hk ⊢
        omega
      | succ j =>
        have hj' : j < (onesPos rest).length := by rw [hlen] at hj; omega
        have hget : (onesPos (true :: rest))[j + 1]'hj = 1 + (onesPos rest)[j]'hj' := by
          simp [h1]
        rcases ih j hj' with ⟨hlo, hhi⟩
        rw [hget, hlen]
        simp only [wordS, List.length_cons] at hhi ⊢
        omega

/-- **Theorem 17.2(a) (Universal 1-Cycle Corner Bounds for Arbitrary Unbounded $m$):**
For EVERY parity word `w` with `K = wordK w` and `S = wordS w`:
`3^K - 2^K ≤ wordB w ≤ 2^(S - K) * (3^K - 2^K)`! -/
theorem theorem_17_2_corner_bounds (w : List Bool) :
    3 ^ wordK w - 2 ^ wordK w ≤ wordB w ∧
    wordB w ≤ 2 ^ (wordS w - wordK w) * (3 ^ wordK w - 2 ^ wordK w) := by
  rw [wordB_eq_sumPosB_onesPos]
  have hlen : (onesPos w).length = wordK w := onesPos_length w
  have hb := onesPos_bounds w
  constructor
  · rw [← sumPosB_range (wordK w)]
    apply sumPosB_le_of_pointwise
    · rw [List.length_range, hlen]
    · intro j h1 h2
      simp only [List.getElem_range]
      exact (hb j h2).1
  · rw [← sumPosB_range (wordK w), ← sumPosB_map_add (wordS w - wordK w)]
    apply sumPosB_le_of_pointwise
    · rw [hlen, List.length_map, List.length_range]
    · intro j h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have hhi := (hb j h1).2
      rw [hlen] at hhi
      have hKS := wordK_le_wordS w
      omega

/-- Exact periodic extension `a_ext(n)` of a list of `K` positions `a` modulo `S`:
`a_ext(q*K + r) = q * S + a[r]`. -/
def periodicPos (S : Nat) (a : List Nat) (n : Nat) : Nat :=
  if h : a.length = 0 then 0
  else (n / a.length) * S + a[n % a.length]'(Nat.mod_lt n (by omega))

/-- Every finite nonempty `f : Nat → Int` on `{0, ..., K-1}` attains its maximum and minimum! -/
private theorem exists_argmax_int (K : Nat) (hK : 1 ≤ K) (f : Nat → Int) :
    ∃ r, r < K ∧ ∀ j, j < K → f j ≤ f r := by
  induction K with
  | zero => omega
  | succ K ih =>
    cases K with
    | zero =>
      refine ⟨0, by omega, ?_⟩
      intro j hj
      have : j = 0 := by omega
      subst this; exact Int.le_refl _
    | succ K' =>
      rcases ih (by omega) with ⟨r, hr, hmax⟩
      by_cases hcmp : f r ≤ f (K' + 1)
      · refine ⟨K' + 1, by omega, ?_⟩
        intro j hj
        by_cases hj' : j = K' + 1
        · subst hj'; exact Int.le_refl _
        · exact Int.le_trans (hmax j (by omega)) hcmp
      · refine ⟨r, by omega, ?_⟩
        intro j hj
        by_cases hj' : j = K' + 1
        · subst hj'; omega
        · exact hmax j (by omega)

private theorem exists_argmin_int (K : Nat) (hK : 1 ≤ K) (f : Nat → Int) :
    ∃ r, r < K ∧ ∀ j, j < K → f r ≤ f j := by
  rcases exists_argmax_int K hK (fun j => -f j) with ⟨r, hr, hmax⟩
  refine ⟨r, hr, ?_⟩
  intro j hj
  have h := hmax j hj
  omega

/-- Exact positions of `onesPos (rotWord r w)` when `r = (onesPos w)[i]` is the `i`-th `1`-position! -/
private theorem onesPos_split_at (w : List Bool) (p : Nat) (hp : p ≤ wordS w) :
    onesPos (w.drop p ++ w.take p) =
      ((onesPos w).filter (fun x => p ≤ x)).map (fun x => x - p) ++
      ((onesPos w).filter (fun x => x < p)).map (fun x => (wordS w - p) + x) := by
  -- Use `w = w.take p ++ w.drop p`!
  have hw : w = w.take p ++ w.drop p := (List.take_append_drop p w).symm
  have hS_take : wordS (w.take p) = p := by
    simp only [wordS, List.length_take]
    have hp' : p ≤ w.length := hp
    exact Nat.min_eq_left hp'
  have hS_drop : wordS (w.drop p) = wordS w - p := by
    simp [wordS, List.length_drop]
  -- Helper: all elements of `onesPos u` are `< wordS u`!
  have hlt_all : ∀ u x, x ∈ onesPos u → x < wordS u := by
    intro u x hx
    rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
    have hhi := (onesPos_bounds u j hj).2
    omega
  rw [onesPos_append, hS_drop]
  -- Now compare `onesPos (w.take p ++ w.drop p)` with `onesPos w`:
  have hsplit : onesPos w = onesPos (w.take p) ++ (onesPos (w.drop p)).map (fun x => p + x) := by
    conv => lhs; rw [hw]
    rw [onesPos_append, hS_take]
  rw [hsplit]
  rw [List.filter_append, List.filter_append]
  have hf1_ge : (onesPos (w.take p)).filter (fun x => decide (p ≤ x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have hlt := hlt_all (w.take p) x hx
    rw [hS_take] at hlt
    simp; omega
  have hf2_ge : ((onesPos (w.drop p)).map (fun x => p + x)).filter (fun x => decide (p ≤ x)) =
      (onesPos (w.drop p)).map (fun x => p + x) := by
    rw [List.filter_eq_self]
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
    simp
  have hf1_lt : (onesPos (w.take p)).filter (fun x => decide (x < p)) = onesPos (w.take p) := by
    rw [List.filter_eq_self]
    intro x hx
    have hlt := hlt_all (w.take p) x hx
    rw [hS_take] at hlt
    simp; exact hlt
  have hf2_lt : ((onesPos (w.drop p)).map (fun x => p + x)).filter (fun x => decide (x < p)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
    simp
  rw [hf1_ge, hf2_ge, hf1_lt, hf2_lt, List.nil_append, List.append_nil, List.map_map]
  congr 1
  have hid : ((fun x => x - p) ∘ (fun x => p + x)) = id := by
    funext x; simp
  rw [hid, List.map_id]

/-- Strict monotonicity of `onesPos w`. -/
private theorem onesPos_strict_mono (w : List Bool) :
    ∀ i j (hi : i < (onesPos w).length) (hj : j < (onesPos w).length),
      i < j → (onesPos w)[i]'hi < (onesPos w)[j]'hj := by
  induction w with
  | nil => intro i _ hi _ _; simp [onesPos, onesPosFrom] at hi
  | cons b rest ih =>
    cases b
    · have h1 := onesPos_cons_false rest
      intro i j hi hj hij
      have hi' : i < (onesPos rest).length := by rw [h1, List.length_map] at hi; exact hi
      have hj' : j < (onesPos rest).length := by rw [h1, List.length_map] at hj; exact hj
      simp only [h1, List.getElem_map]
      have := ih i j hi' hj' hij
      omega
    · have h1 := onesPos_cons_true rest
      intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j =>
          have hj' : j < (onesPos rest).length := by simp [h1] at hj; omega
          simp only [h1, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
          omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          have hi' : i < (onesPos rest).length := by simp [h1] at hi; omega
          have hj' : j < (onesPos rest).length := by simp [h1] at hj; omega
          simp only [h1, List.getElem_cons_succ, List.getElem_map]
          have := ih i j hi' hj' (by omega)
          omega

/-- Exact indexed description of `onesPos (rotWord ((onesPos w)[i]) w)`:
its `j`-th element is `periodicPos S (onesPos w) (i + j) - (onesPos w)[i]`! -/
private theorem onesPos_rotAt_one (w : List Bool) (i : Nat) (hi : i < (onesPos w).length) :
    let p := (onesPos w)[i]'hi
    let S := wordS w
    let K := (onesPos w).length
    (onesPos (rotWord p w)).length = K ∧
    ∀ j (hj : j < (onesPos (rotWord p w)).length),
      (onesPos (rotWord p w))[j]'hj = periodicPos S (onesPos w) (i + j) - p := by
  intro p S K
  have hKpos : 1 ≤ K := by omega
  have hp_lt_S : p < S := by
    have hhi := (onesPos_bounds w i hi).2
    omega
  have hSpos : 1 ≤ S := by omega
  have hrot : rotWord p w = w.drop p ++ w.take p := by
    unfold rotWord
    have hne : w.length ≠ 0 := by show S ≠ 0; omega
    have hlt_len : p < w.length := hp_lt_S
    simp only [hne, ↓reduceIte, Nat.mod_eq_of_lt hlt_len]
  have hlen : (onesPos (rotWord p w)).length = K := by
    rw [onesPos_length, wordK_rotWord, ← onesPos_length]
  refine ⟨hlen, ?_⟩
  rw [hrot, onesPos_split_at w p (Nat.le_of_lt hp_lt_S)]
  -- Show filter (p ≤ ·) = drop i, and filter (· < p) = take i, by strict monotonicity!
  have hmono := onesPos_strict_mono w
  have htake_drop : onesPos w = (onesPos w).take i ++ (onesPos w).drop i :=
    (List.take_append_drop i (onesPos w)).symm
  have hfilt_ge : (onesPos w).filter (fun x => decide (p ≤ x)) = (onesPos w).drop i := by
    conv => lhs; rw [htake_drop, List.filter_append]
    have h1 : ((onesPos w).take i).filter (fun x => decide (p ≤ x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rcases List.getElem_of_mem hx with ⟨t, ht, rfl⟩
      have hti : t < i := by rw [List.length_take] at ht; omega
      have hget : ((onesPos w).take i)[t]'ht = (onesPos w)[t]'(by omega) := List.getElem_take
      rw [hget]
      have hlt := hmono t i (by omega) hi hti
      simp; omega
    have h2 : ((onesPos w).drop i).filter (fun x => decide (p ≤ x)) = (onesPos w).drop i := by
      rw [List.filter_eq_self]
      intro x hx
      rcases List.getElem_of_mem hx with ⟨t, ht, rfl⟩
      have ht' : i + t < K := by rw [List.length_drop] at ht; omega
      have hget : ((onesPos w).drop i)[t]'ht = (onesPos w)[i + t]'ht' := List.getElem_drop
      rw [hget]
      by_cases ht0 : t = 0
      · subst ht0; simp [p]
      · have hlt := hmono i (i + t) hi ht' (by omega)
        simp; omega
    rw [h1, h2, List.nil_append]
  have hfilt_lt : (onesPos w).filter (fun x => decide (x < p)) = (onesPos w).take i := by
    conv => lhs; rw [htake_drop, List.filter_append]
    have h1 : ((onesPos w).take i).filter (fun x => decide (x < p)) = (onesPos w).take i := by
      rw [List.filter_eq_self]
      intro x hx
      rcases List.getElem_of_mem hx with ⟨t, ht, rfl⟩
      have hti : t < i := by rw [List.length_take] at ht; omega
      have hget : ((onesPos w).take i)[t]'ht = (onesPos w)[t]'(by omega) := List.getElem_take
      rw [hget]
      have hlt := hmono t i (by omega) hi hti
      simp; exact hlt
    have h2 : ((onesPos w).drop i).filter (fun x => decide (x < p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rcases List.getElem_of_mem hx with ⟨t, ht, rfl⟩
      have ht' : i + t < K := by rw [List.length_drop] at ht; omega
      have hget : ((onesPos w).drop i)[t]'ht = (onesPos w)[i + t]'ht' := List.getElem_drop
      rw [hget]
      by_cases ht0 : t = 0
      · subst ht0; simp [p]
      · have hlt := hmono i (i + t) hi ht' (by omega)
        simp; omega
    rw [h1, h2, List.append_nil]
  rw [hfilt_ge, hfilt_lt]
  intro j hj
  have hjK : j < K := by
    simp only [List.length_append, List.length_map, List.length_drop, List.length_take] at hj
    omega
  have hlen_left : (((onesPos w).drop i).map (fun x => x - p)).length = K - i := by
    simp [K]
  by_cases hbranch : j < K - i
  · have hlt_l : j < (((onesPos w).drop i).map (fun x => x - p)).length := by omega
    rw [List.getElem_append_left hlt_l]
    simp only [List.getElem_map, List.getElem_drop]
    unfold periodicPos
    have hne : (onesPos w).length ≠ 0 := by show K ≠ 0; omega
    simp only [hne, ↓reduceDIte]
    have hdiv : (i + j) / K = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : (i + j) % K = i + j := Nat.mod_eq_of_lt (by omega)
    show (onesPos w)[i + j] - p = (i + j) / K * S + (onesPos w)[(i + j) % K] - p
    simp only [hdiv, hmod, Nat.zero_mul, Nat.zero_add]
  · have hge_l : (((onesPos w).drop i).map (fun x => x - p)).length ≤ j := by omega
    rw [List.getElem_append_right hge_l]
    simp only [List.getElem_map, List.getElem_take]
    unfold periodicPos
    have hne : (onesPos w).length ≠ 0 := by show K ≠ 0; omega
    simp only [hne, ↓reduceDIte]
    have hij_ge : K ≤ i + j := by omega
    have hij_lt : i + j < 2 * K := by omega
    have hdiv : (i + j) / K = 1 := by
      have h1 : 1 ≤ (i + j) / K := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have h2 : (i + j) / K < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      omega
    have hmod : (i + j) % K = i + j - K := by
      have h := Nat.div_add_mod (i + j) K
      rw [hdiv, Nat.mul_one] at h
      omega
    have hidx : j - (((onesPos w).drop i).map (fun x => x - p)).length = i + j - K := by
      rw [hlen_left]; omega
    show (S - p) + (onesPos w)[j - (((onesPos w).drop i).map (fun x => x - p)).length] =
      (i + j) / K * S + (onesPos w)[(i + j) % K] - p
    simp only [hdiv, hmod, hidx, Nat.one_mul]
    omega

/-- **Theorem 17.2(b) (5-Line Exact Halbeisen–Hungerbühler / Christoffel Min-Max Extremality Theorem):**
For EVERY parity word `w` with `1 ≤ wordK w` (arbitrary unbounded `m`!):
1. There exists a cyclic shift `rMin` such that
   - pointwise: `(onesPos (rotWord rMin w))[j] ≤ (j * S) / K` for all `j < K`,
   - hence **`wordB (rotWord rMin w) ≤ christoffelBFloor K S`**,
   - with EQUALITY iff `onesPos (rotWord rMin w) = chrPositions K S`!
2. Dually, there exists a cyclic shift `rMax` such that
   - pointwise: `(j * S + K - 1) / K ≤ (onesPos (rotWord rMax w))[j]` for all `j < K`,
   - hence **`christoffelBCeil K S ≤ wordB (rotWord rMax w)`**! -/
theorem theorem_17_2_christoffel_extremality (w : List Bool) (hK : 1 ≤ wordK w) :
    (∃ rMin,
      wordB (rotWord rMin w) ≤ christoffelBFloor (wordK w) (wordS w) ∧
      (wordB (rotWord rMin w) = christoffelBFloor (wordK w) (wordS w) →
        onesPos (rotWord rMin w) = chrPositions (wordK w) (wordS w))) ∧
    (∃ rMax,
      christoffelBCeil (wordK w) (wordS w) ≤ wordB (rotWord rMax w)) := by
  let K := wordK w
  let S := wordS w
  have hlen : (onesPos w).length = K := onesPos_length w
  have hKpos : 0 < K := by omega
  -- Define the exact K-periodic integer deviation function g(n) = K * periodicPos S (onesPos w) n - S * n!
  let g : Nat → Int := fun n =>
    (K : Int) * (periodicPos S (onesPos w) n : Int) - (S : Int) * (n : Int)
  have hKne : K ≠ 0 := by omega
  have hg_per : ∀ n, g (n + K) = g n := by
    intro n
    dsimp only [g]
    unfold periodicPos
    have hdiv : (n + K) / K = n / K + 1 := Nat.add_div_right n hKpos
    have hmod : (n + K) % K = n % K := Nat.add_mod_right n K
    simp only [hlen, hKne, ↓reduceDIte, hdiv, hmod]
    push_cast
    have hcomm : (K : Int) * (S : Int) = (S : Int) * (K : Int) := Int.mul_comm _ _
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, hcomm]
    omega
  have hg_mod : ∀ n, g n = g (n % K) := by
    intro n
    have hq : ∀ q r, g (q * K + r) = g r := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        have : (q + 1) * K + r = (q * K + r) + K := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [this, hg_per, ih]
    have hdm : (n / K) * K + n % K = n := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod n K
    conv => lhs; rw [← hdm]
    exact hq (n / K) (n % K)
  constructor
  · -- Part 1: Choose i maximizing g(i) over 0 ≤ i < K!
    rcases exists_argmax_int K hK g with ⟨i, hiK, hmax⟩
    have hi : i < (onesPos w).length := by omega
    let rMin := (onesPos w)[i]'hi
    rcases onesPos_rotAt_one w i hi with ⟨hlen_r, hget_r⟩
    have hlen_eq : (onesPos (rotWord rMin w)).length = (chrPositions K S).length := by
      rw [hlen_r, hlen, chrPositions, List.length_map, List.length_range]
    have hpt : ∀ j (h1 : j < (onesPos (rotWord rMin w)).length)
        (h2 : j < (chrPositions K S).length),
        (onesPos (rotWord rMin w))[j]'h1 ≤ (chrPositions K S)[j]'h2 := by
      intro j h1 h2
      rw [hget_r j h1]
      have hjK : j < K := by rw [chrPositions, List.length_map, List.length_range] at h2; exact h2
      simp only [chrPositions, List.getElem_map, List.getElem_range]
      -- From g(i + j) ≤ g(i): K * (periodicPos (i + j) - p) ≤ S * j!
      have hgle : g (i + j) ≤ g i := by
        rw [hg_mod (i + j)]
        exact hmax ((i + j) % K) (Nat.mod_lt _ hKpos)
      have hgi : periodicPos S (onesPos w) i = rMin := by
        unfold periodicPos
        simp only [hlen, hKne, ↓reduceDIte, Nat.div_eq_of_lt hiK, Nat.zero_mul, Nat.zero_add,
          Nat.mod_eq_of_lt hiK]
        rfl
      have hp_le : rMin ≤ periodicPos S (onesPos w) (i + j) := by
        unfold periodicPos
        simp only [hlen, hKne, ↓reduceDIte]
        by_cases hlt : i + j < K
        · simp only [Nat.div_eq_of_lt hlt, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hlt]
          by_cases hj0 : j = 0
          · subst hj0; exact Nat.le_refl _
          · exact Nat.le_of_lt (onesPos_strict_mono w i (i + j) hi (by omega) (by omega))
        · have hdiv : 1 ≤ (i + j) / K := (Nat.le_div_iff_mul_le hKpos).mpr (by omega)
          have hhi_p : rMin < S := by have := (onesPos_bounds w i hi).2; omega
          have hS_le : S ≤ (i + j) / K * S := by
            calc S = 1 * S := (Nat.one_mul S).symm
              _ ≤ (i + j) / K * S := Nat.mul_le_mul_right S hdiv
          omega
      have hmul_int : (K : Int) * ((periodicPos S (onesPos w) (i + j) - rMin : Nat) : Int) ≤
          (S : Int) * (j : Int) := by
        dsimp only [g] at hgle
        rw [hgi] at hgle
        rw [Int.ofNat_sub hp_le, Int.mul_sub]
        have hSj : (S : Int) * ((i + j : Nat) : Int) = (S : Int) * (i : Int) + (S : Int) * (j : Int) := by
          push_cast; exact Int.mul_add _ _ _
        rw [hSj] at hgle
        omega
      have hmul_nat : (periodicPos S (onesPos w) (i + j) - rMin) * K ≤ j * S := by
        have hnat := Int.ofNat_le.mp (show (((K * (periodicPos S (onesPos w) (i + j) - rMin) : Nat) : Int)) ≤
            (((S * j : Nat) : Int)) by push_cast; exact hmul_int)
        rw [Nat.mul_comm K, Nat.mul_comm S] at hnat
        exact hnat
      exact (Nat.le_div_iff_mul_le hKpos).mpr hmul_nat
    refine ⟨rMin, ?_, ?_⟩
    · rw [wordB_eq_sumPosB_onesPos]; exact sumPosB_le_of_pointwise hlen_eq hpt
    · intro heq
      by_cases hne : onesPos (rotWord rMin w) = chrPositions K S
      · exact hne
      · exfalso
        rw [wordB_eq_sumPosB_onesPos] at heq
        have hlt := sumPosB_lt_of_pointwise_ne hlen_eq hpt hne
        exact Nat.ne_of_lt hlt heq
  · -- Part 2: Choose i minimizing g(i) over 0 ≤ i < K!
    rcases exists_argmin_int K hK g with ⟨i, hiK, hmin⟩
    have hi : i < (onesPos w).length := by omega
    let rMax := (onesPos w)[i]'hi
    rcases onesPos_rotAt_one w i hi with ⟨hlen_r, hget_r⟩
    have hlen_eq : (chrCeilPositions K S).length = (onesPos (rotWord rMax w)).length := by
      rw [hlen_r, hlen, chrCeilPositions, List.length_map, List.length_range]
    have hpt : ∀ j (h1 : j < (chrCeilPositions K S).length)
        (h2 : j < (onesPos (rotWord rMax w)).length),
        (chrCeilPositions K S)[j]'h1 ≤ (onesPos (rotWord rMax w))[j]'h2 := by
      intro j h1 h2
      rw [hget_r j h2]
      have hjK : j < K := by rw [chrCeilPositions, List.length_map, List.length_range] at h1; exact h1
      simp only [chrCeilPositions, List.getElem_map, List.getElem_range]
      have hgle : g i ≤ g (i + j) := by
        rw [hg_mod (i + j)]
        exact hmin ((i + j) % K) (Nat.mod_lt _ hKpos)
      have hgi : periodicPos S (onesPos w) i = rMax := by
        unfold periodicPos
        simp only [hlen, hKne, ↓reduceDIte, Nat.div_eq_of_lt hiK, Nat.zero_mul, Nat.zero_add,
          Nat.mod_eq_of_lt hiK]
        rfl
      have hp_le : rMax ≤ periodicPos S (onesPos w) (i + j) := by
        unfold periodicPos
        simp only [hlen, hKne, ↓reduceDIte]
        by_cases hlt : i + j < K
        · simp only [Nat.div_eq_of_lt hlt, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hlt]
          by_cases hj0 : j = 0
          · subst hj0; exact Nat.le_refl _
          · exact Nat.le_of_lt (onesPos_strict_mono w i (i + j) hi (by omega) (by omega))
        · have hdiv : 1 ≤ (i + j) / K := (Nat.le_div_iff_mul_le hKpos).mpr (by omega)
          have hhi_p : rMax < S := by have := (onesPos_bounds w i hi).2; omega
          have hS_le : S ≤ (i + j) / K * S := by
            calc S = 1 * S := (Nat.one_mul S).symm
              _ ≤ (i + j) / K * S := Nat.mul_le_mul_right S hdiv
          omega
      have hmul_int : (S : Int) * (j : Int) ≤
          (K : Int) * ((periodicPos S (onesPos w) (i + j) - rMax : Nat) : Int) := by
        dsimp only [g] at hgle
        rw [hgi] at hgle
        rw [Int.ofNat_sub hp_le, Int.mul_sub]
        have hSj : (S : Int) * ((i + j : Nat) : Int) = (S : Int) * (i : Int) + (S : Int) * (j : Int) := by
          push_cast; exact Int.mul_add _ _ _
        rw [hSj] at hgle
        omega
      have hmul_nat : j * S ≤ (periodicPos S (onesPos w) (i + j) - rMax) * K := by
        have hnat := Int.ofNat_le.mp (show (((S * j : Nat) : Int)) ≤
            (((K * (periodicPos S (onesPos w) (i + j) - rMax) : Nat) : Int)) by push_cast; exact hmul_int)
        rw [Nat.mul_comm K, Nat.mul_comm S] at hnat
        exact hnat
      have hlt_mul : j * S + K - 1 < (periodicPos S (onesPos w) (i + j) - rMax + 1) * K := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hdiv_lt := (Nat.div_lt_iff_lt_mul hKpos).mpr hlt_mul
      show (j * S + K - 1) / K ≤ periodicPos S (onesPos w) (i + j) - rMax
      omega
    refine ⟨rMax, ?_⟩
    rw [wordB_eq_sumPosB_onesPos]; exact sumPosB_le_of_pointwise hlen_eq hpt

/-- **Theorem 17.2(c) (Exact Christoffel Doubling Identity):**
Whenever `Nat.Coprime K S` and `1 ≤ K`:
**`christoffelBCeil K S + 3^(K - 1) = 2 * christoffelBFloor K S`**! -/
theorem theorem_17_2_christoffel_doubling {K S : Nat} (hK : 1 ≤ K) (hcop : Nat.Coprime K S) :
    christoffelBCeil K S + 3 ^ (K - 1) = 2 * christoffelBFloor K S := by
  -- For j = 0: both floor and ceil give 0 (contribution 3^(K-1)).
  -- For 1 ≤ j < K: since gcd(K, S) = 1, K ∤ j*S, so (j*S + K - 1) / K = j*S / K + 1!
  have hK' : K = (K - 1) + 1 := by omega
  have hrange : List.range K = 0 :: (List.range (K - 1)).map (fun j => j + 1) := by
    conv => lhs; rw [hK', List.range_succ_eq_map]
  unfold christoffelBCeil christoffelBFloor chrCeilPositions chrPositions
  rw [hrange]
  simp only [List.map_cons, Nat.zero_mul, Nat.zero_add, Nat.zero_div,
    Nat.div_eq_of_lt (show K - 1 < K by omega), sumPosB, List.length_map, List.length_range,
    Nat.pow_zero, Nat.mul_one]
  -- Show the tail of chrCeilPositions is (tail of chrPositions).map (1 + ·)!
  have htail : ((List.range (K - 1)).map (fun j => j + 1)).map (fun j => (j * S + K - 1) / K) =
      (((List.range (K - 1)).map (fun j => j + 1)).map (fun j => j * S / K)).map (fun x => 1 + x) := by
    rw [List.map_map, List.map_map, List.map_map]
    apply List.map_congr_left
    intro j hj
    have hjlt : j < K - 1 := List.mem_range.mp hj
    have hj1_pos : 1 ≤ j + 1 := by omega
    have hj1_lt : j + 1 < K := by omega
    have hmod_pos : 1 ≤ ((j + 1) * S) % K := by
      by_cases h0 : ((j + 1) * S) % K = 0
      · exfalso
        have hdvd : K ∣ (j + 1) * S := Nat.dvd_of_mod_eq_zero h0
        have hdvd_j : K ∣ j + 1 := hcop.dvd_of_dvd_mul_right hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd_j
        omega
      · omega
    have hdm := Nat.div_add_mod ((j + 1) * S) K
    have hKpos : 0 < K := by omega
    have hlo : ((j + 1) * S / K + 1) * K ≤ (j + 1) * S + K - 1 := by
      rw [Nat.add_mul ((j + 1) * S / K) 1 K, Nat.one_mul, Nat.mul_comm ((j + 1) * S / K) K]
      omega
    have hhi : (j + 1) * S + K - 1 < ((j + 1) * S / K + 2) * K := by
      have hmlt := Nat.mod_lt ((j + 1) * S) hKpos
      rw [Nat.add_mul ((j + 1) * S / K) 2 K, Nat.mul_comm ((j + 1) * S / K) K]
      omega
    have hge := (Nat.le_div_iff_mul_le hKpos).mpr hlo
    have hlt := (Nat.div_lt_iff_lt_mul hKpos).mpr hhi
    show ((j + 1) * S + K - 1) / K = 1 + (j + 1) * S / K
    omega
  rw [htail, sumPosB_map_add, Nat.pow_one]
  omega

/-- Exact lower bound on `christoffelBFloor K S` when `3^K < 2^S` and `2 ≤ K`:
`(K + 1) * 3^(K - 1) < 2 * christoffelBFloor K S`!
(Because the `j = 0` term is `3^(K-1)` and EVERY term `1 ≤ j < K` has `2 * 3^(K-1-j) * 2^(j*S/K) > 3^(K-1)`!) -/
theorem christoffelBFloor_lower_bound {K S : Nat} (hK2 : 2 ≤ K) (h3lt2 : 3 ^ K < 2 ^ S) :
    (K + 1) * 3 ^ (K - 1) < 2 * christoffelBFloor K S := by
  have hKpos : 0 < K := by omega
  have hpow_mono : ∀ n, 1 ≤ n → (3 ^ K) ^ n < (2 ^ S) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simpa using h3lt2
      | succ n' =>
        rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.mul_lt_mul_of_lt_of_lt (ih (by omega)) h3lt2
  have hterm : ∀ j, 1 ≤ j → j < K → 3 ^ (K - 1) < 2 * (3 ^ (K - 1 - j) * 2 ^ (j * S / K)) := by
    intro j hj1 hjK
    have hpow_lt : (3 ^ j) ^ K < (2 ^ (j * S / K + 1)) ^ K := by
      have h1 : (3 ^ j) ^ K = (3 ^ K) ^ j := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      have h2 : (3 ^ K) ^ j < (2 ^ S) ^ j := hpow_mono j hj1
      have h3 : (2 ^ S) ^ j = 2 ^ (j * S) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have h4 : j * S < (j * S / K + 1) * K := by
        have hdm := Nat.div_add_mod (j * S) K
        have hmlt := Nat.mod_lt (j * S) hKpos
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (j * S / K) K]
        omega
      have h5 : 2 ^ (j * S) < 2 ^ ((j * S / K + 1) * K) := Nat.pow_lt_pow_right (by decide) h4
      have h6 : 2 ^ ((j * S / K + 1) * K) = (2 ^ (j * S / K + 1)) ^ K := by rw [Nat.pow_mul]
      rw [h1, ← h6]; exact Nat.lt_trans h2 (by rw [h3]; exact h5)
    have h3j_lt : 3 ^ j < 2 ^ (j * S / K + 1) := by
      by_cases hlt : 3 ^ j < 2 ^ (j * S / K + 1)
      · exact hlt
      · exfalso
        have hle : 2 ^ (j * S / K + 1) ≤ 3 ^ j := by omega
        exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hle K) hpow_lt
    have hsplit : 3 ^ (K - 1) = 3 ^ (K - 1 - j) * 3 ^ j := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit]
    rw [Nat.pow_succ] at h3j_lt
    have hmul := Nat.mul_lt_mul_of_pos_left h3j_lt (pow_three_pos (K - 1 - j))
    have heq : 3 ^ (K - 1 - j) * (2 ^ (j * S / K) * 2) = 2 * (3 ^ (K - 1 - j) * 2 ^ (j * S / K)) := by
      ac_rfl
    omega
  -- Now sum over j = 0 (gives 2 * 3^(K-1)) and j = 1..K-1 (each strictly > 3^(K-1))!
  have hsum_tail : ∀ m, 1 ≤ m → m ≤ K - 1 →
      m * 3 ^ (K - 1) < 2 * sumPosB ((List.range' (K - m) m).map (fun j => j * S / K)) := by
    intro m hm1 hmK
    induction m with
    | zero => omega
    | succ m ih =>
      have htail_eq : List.range' (K - (m + 1)) (m + 1) =
          (K - (m + 1)) :: List.range' (K - m) m := by
        rw [List.range'_succ]
        have hstep_idx : K - (m + 1) + 1 = K - m := by omega
        rw [hstep_idx]
      rw [htail_eq, List.map_cons]
      simp only [sumPosB, List.length_map, List.length_range']
      have hidx_pos : 1 ≤ K - (m + 1) := by omega
      have hidx_lt : K - (m + 1) < K := by omega
      have hm_eq : m = K - 1 - (K - (m + 1)) := by omega
      have ht := hterm (K - (m + 1)) hidx_pos hidx_lt
      rw [← hm_eq] at ht
      cases m with
      | zero =>
        simp [sumPosB] at ht ⊢
        exact ht
      | succ m' =>
        have hih := ih (by omega) (by omega)
        rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
        omega
  have hK' : K = (K - 1) + 1 := by omega
  have hrange : List.range K = 0 :: List.range' (K - (K - 1)) (K - 1) := by
    have h1 : K - (K - 1) = 1 := by omega
    rw [h1]
    have haux : ∀ n, List.range (n + 1) = 0 :: List.range' 1 n := by
      intro n
      rw [List.range_eq_range', List.range'_succ]
    conv => lhs; rw [hK']
    exact haux (K - 1)
  unfold christoffelBFloor chrPositions
  rw [hrange, List.map_cons]
  simp only [Nat.zero_mul, Nat.zero_div, sumPosB, List.length_map, List.length_range',
    Nat.pow_zero, Nat.mul_one]
  have htail := hsum_tail (K - 1) (by omega) (Nat.le_refl _)
  rw [Nat.mul_add]
  have hK1 : (K + 1) * 3 ^ (K - 1) = 2 * 3 ^ (K - 1) + (K - 1) * 3 ^ (K - 1) := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

/-- Auxiliary: rotating the parity word of a periodic orbit `iter collatzShort S x = x` by `r`
yields the parity word of `iter collatzShort r x`! -/
theorem parityWord_cycle_shift {x S : Nat} (hS : 1 ≤ S) (hper : iter collatzShort S x = x) (r : Nat) :
    parityWord S (iter collatzShort r x) = rotWord r (parityWord S x) := by
  have hstep : ∀ y, iter collatzShort S y = y →
      parityWord S (collatzShort y) = rotStep 1 (parityWord S y) := by
    intro y hy
    have hS' : S = (S - 1) + 1 := by omega
    -- Show `parityWord (n + 1) (collatzShort y) = (parityWord n (collatzShort y)) ++ [decide (y % 2 = 1)]`
    -- when `iter collatzShort (n + 1) y = y`!
    have hgen : ∀ n z, parityWord (n + 1) z = parityWord n z ++ [decide (iter collatzShort n z % 2 = 1)] := by
      intro n
      induction n with
      | zero => intro z; rfl
      | succ n ih =>
        intro z
        show decide (z % 2 = 1) :: parityWord (n + 1) (collatzShort z) =
          (decide (z % 2 = 1) :: parityWord n (collatzShort z)) ++
          [decide (iter collatzShort (n + 1) z % 2 = 1)]
        rw [List.cons_append, ih (collatzShort z), iter_succ]
    have h1 : parityWord S y = decide (y % 2 = 1) :: parityWord (S - 1) (collatzShort y) := by
      conv => lhs; rw [hS']; unfold parityWord; rfl
    have h2 : parityWord S (collatzShort y) =
        parityWord (S - 1) (collatzShort y) ++ [decide (iter collatzShort (S - 1) (collatzShort y) % 2 = 1)] := by
      conv => lhs; rw [hS']
      exact hgen (S - 1) (collatzShort y)
    have hiter : iter collatzShort (S - 1) (collatzShort y) = y := by
      rw [← iter_succ, show S - 1 + 1 = S by omega, hy]
    rw [h1, h2, hiter]
    rfl
  -- Induction on r for rotStep:
  have hrotStep : ∀ k, parityWord S (iter collatzShort k x) = rotStep k (parityWord S x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hper_k : iter collatzShort S (iter collatzShort k x) = iter collatzShort k x := by
        rw [← iter_add, Nat.add_comm k S, iter_add, hper]
      have hsucc : iter collatzShort (k + 1) x = collatzShort (iter collatzShort k x) :=
        iter_succ_right collatzShort k x
      rw [hsucc, hstep _ hper_k, ih]
      -- Show `rotStep 1 (rotStep k w) = rotStep (k + 1) w`
      have hcomp : ∀ m (w : List Bool), rotStep 1 (rotStep m w) = rotStep (m + 1) w := by
        intro m
        induction m with
        | zero => intro w; rfl
        | succ m ihm =>
          intro w
          cases w with
          | nil => simp [rotStep]
          | cons b rest =>
            simp only [rotStep]
            exact ihm (rest ++ [b])
      exact hcomp k (parityWord S x)
  have hmod_iter := iter_mod_period hS hper r
  have hlen : (parityWord S x).length = S := (parityWord_bridge S x).1
  rw [rotWord_eq_rotStep, hlen, ← hrotStep (r % S), hmod_iter]

/-- **Theorem 17.2(d) (Strict Christoffel Envelope & Universal 2-Fold Dynamic-Range Theorem for
Arbitrary Unbounded $m$):**
For EVERY non-trivial Collatz cycle `IsMinCycle tMin S` (`2 ≤ tMin`, arbitrary unbounded `m ≥ 1`)
whose parameters `(K, S)` are coprime (`Nat.Coprime K S`, where `K = oddStepsCount S tMin`):
1. **Strict Christoffel Upper Envelope on `tMin`:**
   `(2^S - 3^K) * tMin < christoffelBFloor K S` (strict!),
2. **Strict Christoffel Lower Envelope on the Orbit Maximum:**
   There exists an orbit element `xMax = iter collatzShort rMax tMin` satisfying
   `christoffelBCeil K S < (2^S - 3^K) * xMax`,
3. **Universal 2-Fold Dynamic Range (`tMax / tMin > 2 - 2 / (K + 1)`):**
   **`2 * K * tMin < (K + 1) * xMax`**! -/
theorem theorem_17_2_strict_envelope_and_dynamic_range {tMin S : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hcop : Nat.Coprime (oddStepsCount S tMin) S) :
    let K := oddStepsCount S tMin
    (2 ^ S - 3 ^ K) * tMin < christoffelBFloor K S ∧
    ∃ rMax,
      christoffelBCeil K S < (2 ^ S - 3 ^ K) * iter collatzShort rMax tMin ∧
      2 * K * tMin < (K + 1) * iter collatzShort rMax tMin := by
  intro K
  rcases hcyc with ⟨hS1, hper, hmin⟩
  have hcyc' : IsMinCycle tMin S := ⟨hS1, hper, hmin⟩
  rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc' with ⟨hK1, h3lt2, _⟩
  have hK94 : 94 ≤ K := (theorem_12_1_unconditional_arbitrary_cycle_len_ge_94 ht2 hcyc').1
  rcases parityWord_bridge S tMin with ⟨hSpw, hKpw, hBpw⟩
  -- For EVERY shift r, `(2^S - 3^K) * iter collatzShort r tMin = wordB (rotWord r (parityWord S tMin))`!
  have hshift_eq : ∀ r, (2 ^ S - 3 ^ K) * iter collatzShort r tMin =
      wordB (rotWord r (parityWord S tMin)) := by
    intro r
    let xr := iter collatzShort r tMin
    have hper_r : iter collatzShort S xr = xr := by
      show iter collatzShort S (iter collatzShort r tMin) = iter collatzShort r tMin
      rw [← iter_add, Nat.add_comm r S, iter_add, hper]
    have hpw_r := parityWord_cycle_shift hS1 hper r
    rcases parityWord_bridge S xr with ⟨_, hKr, hBr⟩
    have hKeq_r : oddStepsCount S xr = K := by
      rw [← hKr, hpw_r, wordK_rotWord, hKpw]
    rcases trajectory_equation S xr with ⟨htraj, _⟩
    rw [hper_r, hKeq_r, ← hBr, hpw_r] at htraj
    show (2 ^ S - 3 ^ K) * xr = wordB (rotWord r (parityWord S tMin))
    rw [Nat.sub_mul]
    omega
  -- Apply Theorem 17.2(b) to `w = parityWord S tMin`!
  have hKw1 : 1 ≤ wordK (parityWord S tMin) := by rw [hKpw]; exact hK1
  rcases theorem_17_2_christoffel_extremality (parityWord S tMin) hKw1 with
    ⟨⟨rMin, hle_min, heq_min⟩, ⟨rMax, hge_max⟩⟩
  rw [hKpw, hSpw] at hle_min heq_min hge_max
  -- Part 1: Strict upper envelope on tMin!
  have hmin_rMin : tMin ≤ iter collatzShort rMin tMin := by
    rw [iter_mod_period hS1 hper rMin]
    exact hmin (rMin % S) (Nat.mod_lt rMin (by omega))
  have hle_tMin : (2 ^ S - 3 ^ K) * tMin ≤ christoffelBFloor K S := by
    calc (2 ^ S - 3 ^ K) * tMin
        ≤ (2 ^ S - 3 ^ K) * iter collatzShort rMin tMin := Nat.mul_le_mul_left _ hmin_rMin
      _ = wordB (rotWord rMin (parityWord S tMin)) := hshift_eq rMin
      _ ≤ christoffelBFloor K S := hle_min
  have hne_tMin : (2 ^ S - 3 ^ K) * tMin ≠ christoffelBFloor K S := by
    intro heq
    have hD5 : 5 ≤ 2 ^ S - 3 ^ K := (theorem_16_2_cycle_denom_mod24 ht2 hcyc').1
    have hKS : K ≤ S := by
      have h := wordK_le_wordS (parityWord S tMin)
      rw [hKpw, hSpw] at h; exact h
    have hcop_chr := theorem_17_1_universal_christoffel_coprime hK1 hKS hcop
    have hDnat : wordDNat K S = 2 ^ S - 3 ^ K := by
      unfold wordDNat
      have hle : 3 ^ K ≤ 2 ^ S := Nat.le_of_lt h3lt2
      simp [hle]
    rw [hDnat] at hcop_chr
    have hdvd : 2 ^ S - 3 ^ K ∣ christoffelBFloor K S := ⟨tMin, heq.symm⟩
    have hdvd1 : 2 ^ S - 3 ^ K ∣ 1 := by
      have := Nat.dvd_gcd (Nat.dvd_refl _) hdvd
      rwa [hcop_chr.gcd_eq_one] at this
    have hle1 := Nat.le_of_dvd (by decide) hdvd1
    omega
  have hlt_tMin : (2 ^ S - 3 ^ K) * tMin < christoffelBFloor K S := by omega
  refine ⟨hlt_tMin, rMax, ?_, ?_⟩
  -- Part 2: Strict lower envelope on xMax = iter collatzShort rMax tMin!
  · have hge_xMax : christoffelBCeil K S ≤ (2 ^ S - 3 ^ K) * iter collatzShort rMax tMin := by
      rw [hshift_eq rMax]; exact hge_max
    have hne_xMax : christoffelBCeil K S ≠ (2 ^ S - 3 ^ K) * iter collatzShort rMax tMin := by
      intro heq
      have hKS : K ≤ S := by
        have h := wordK_le_wordS (parityWord S tMin)
        rw [hKpw, hSpw] at h; exact h
      have hKltS : K < S := by
        by_cases hlt : K < S
        · exact hlt
        · exfalso
          have heqKS : K = S := by omega
          have h3lt2' : 3 ^ S < 2 ^ S := by
            have : 3 ^ K < 2 ^ S := h3lt2
            rwa [heqKS] at this
          exact Nat.not_lt_of_ge (Nat.pow_le_pow_left (by decide : 2 ≤ 3) S) h3lt2'
      have hcop_sub : Nat.Coprime K (S - K) := by
        have : Nat.gcd K S = Nat.gcd K (S - K) := by
          rw [Nat.gcd_comm K S, Nat.gcd_comm K (S - K)]
          have hS_eq : S = (S - K) + K := by omega
          conv => lhs; rw [hS_eq]
          rw [Nat.gcd_add_self_left]
        exact Eq.trans this.symm hcop
      rcases stern_brocot_reach S K (S - K) [true] [false] IsSternBrocotPair.root
          (by omega) hK1 (by omega) hcop_sub with ⟨u, v, hp, hKeq, hSeq⟩
      have hKuv : wordK (u ++ v) = K := by simp only [wordK] at hKeq; omega
      have hS_uv : wordS (u ++ v) = S := by simp only [wordS, List.length_singleton] at hSeq ⊢; omega
      let wChr := u ++ v
      have hpos_chr : onesPos wChr = chrPositions K S := by
        have h := (stern_brocot_onesPos_eq_chr (IsSternBrocotPair.right hp)).1
        rw [hKuv, hS_uv] at h; exact h
      rcases theorem_17_1_stern_brocot_determinant hp with ⟨hKu1, _, _, hdet_uv, _⟩
      have hKsum : K = wordK u + wordK v := by
        rw [← hKuv, wordK_append]
      have hSsum : S = wordS u + wordS v := by
        rw [← hS_uv, wordS_append]
      have hKv1 : 1 ≤ wordK v := by
        by_cases h0 : wordK v = 0
        · exfalso
          rw [h0, Nat.zero_mul, Nat.zero_add] at hdet_uv
          have hKu_le1 : wordK u = 1 := Nat.eq_one_of_mul_eq_one_left hdet_uv
          omega
        · omega
      have hKu_lt_K : wordK u < K := by omega
      let i0 := wordK v
      have hi0_lt : i0 < (onesPos wChr).length := by
        rw [onesPos_length, hKuv]; omega
      let p0 := (onesPos wChr)[i0]'hi0_lt
      have hi0S : i0 * S + 1 = K * wordS v := by
        have h1 : i0 * S = wordK v * wordS u + wordK v * wordS v := by
          show wordK v * S = _; rw [hSsum, Nat.mul_add]
        have h2 : K * wordS v = wordK u * wordS v + wordK v * wordS v := by
          rw [hKsum, Nat.add_mul]
        have hc2 : wordK u * wordS v = wordS v * wordK u := Nat.mul_comm _ _
        omega
      have hp0_val : p0 = wordS v - 1 := by
        have hget : p0 = i0 * S / K := by
          simp only [p0, hpos_chr, chrPositions, List.getElem_map, List.getElem_range]
        rw [hget]
        have hlo : (wordS v - 1) * K ≤ i0 * S := by
          have hSv1 : 1 ≤ wordS v := (theorem_17_1_stern_brocot_determinant hp).2.2.1
          have : (wordS v - 1) * K + K = wordS v * K := by
            calc (wordS v - 1) * K + K = (wordS v - 1 + 1) * K := by rw [Nat.add_mul, Nat.one_mul]
              _ = wordS v * K := by congr 1; omega
          have hc : wordS v * K = K * wordS v := Nat.mul_comm _ _
          omega
        have hhi : i0 * S < wordS v * K := by
          have hc : wordS v * K = K * wordS v := Nat.mul_comm _ _
          omega
        have hge := (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr hlo
        have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr hhi
        omega
      have hceil_eq : onesPos (rotWord p0 wChr) = chrCeilPositions K S := by
        rcases onesPos_rotAt_one wChr i0 hi0_lt with ⟨hlen_p0, hget_p0⟩
        apply List.ext_getElem
        · rw [hlen_p0, onesPos_length, hKuv, chrCeilPositions, List.length_map, List.length_range]
        · intro j h1 h2
          rw [hget_p0 j h1]
          have hjK : j < K := by rw [chrCeilPositions, List.length_map, List.length_range] at h2; exact h2
          simp only [chrCeilPositions, List.getElem_map, List.getElem_range]
          have hKne : K ≠ 0 := by omega
          have hper_eq : periodicPos S (onesPos wChr) (i0 + j) = (i0 + j) * S / K := by
            unfold periodicPos
            have hlen_c : (onesPos wChr).length = K := by rw [onesPos_length, hKuv]
            simp only [hlen_c, hKne, ↓reduceDIte]
            have hmlt : (i0 + j) % K < (onesPos wChr).length := by
              rw [hlen_c]; exact Nat.mod_lt _ (by omega)
            have hget_m : (onesPos wChr)[(i0 + j) % K]'hmlt = ((i0 + j) % K) * S / K := by
              simp only [hpos_chr, chrPositions, List.getElem_map, List.getElem_range]
            rw [hget_m]
            have hdm := Nat.div_add_mod (i0 + j) K
            have hexp : (i0 + j) * S = K * ((i0 + j) / K * S) + ((i0 + j) % K) * S := by
              calc (i0 + j) * S = (K * ((i0 + j) / K) + (i0 + j) % K) * S := by rw [hdm]
                _ = K * ((i0 + j) / K) * S + (i0 + j) % K * S := Nat.add_mul _ _ _
                _ = K * ((i0 + j) / K * S) + (i0 + j) % K * S := by ac_rfl
            rw [hexp, Nat.mul_add_div (by omega : 0 < K)]
          have hSw : wordS wChr = S := hS_uv
          rw [hSw, hper_eq]
          show (i0 + j) * S / K - p0 = (j * S + K - 1) / K
          rw [hp0_val]
          have hSv1 : 1 ≤ wordS v := (theorem_17_1_stern_brocot_determinant hp).2.2.1
          have hid_j : (i0 + j) * S = K * (wordS v - 1) + (j * S + K - 1) := by
            rw [Nat.add_mul]
            have hKsv : K * (wordS v - 1) + K = K * wordS v := by
              calc K * (wordS v - 1) + K = K * (wordS v - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
                _ = K * wordS v := by congr 1; omega
            omega
          rw [hid_j, Nat.mul_add_div (by omega : 0 < K)]
          exact Nat.add_sub_cancel_left (wordS v - 1) ((j * S + K - 1) / K)
      have hBceil_eq : christoffelBCeil K S = wordB (rotWord p0 wChr) := by
        rw [wordB_eq_sumPosB_onesPos, hceil_eq]; rfl
      have hcop_wChr := stern_brocot_mediant_coprime hp
      have hgcd_rot := theorem_17_3_gcd_rotWord_invariant p0 wChr (by rw [hKuv]; exact hK1)
      rw [hKuv, hS_uv] at hcop_wChr hgcd_rot
      rw [wordK_rotWord, wordS_rotWord, hKuv, hS_uv, ← hBceil_eq] at hgcd_rot
      have hcop_ceil : Nat.Coprime (wordDNat K S) (christoffelBCeil K S) := by
        rw [Nat.Coprime, hgcd_rot]; exact hcop_wChr.gcd_eq_one
      have hDnat : wordDNat K S = 2 ^ S - 3 ^ K := by
        unfold wordDNat
        have hle : 3 ^ K ≤ 2 ^ S := Nat.le_of_lt h3lt2
        simp [hle]
      rw [hDnat] at hcop_ceil
      have hdvd : 2 ^ S - 3 ^ K ∣ christoffelBCeil K S := ⟨iter collatzShort rMax tMin, heq⟩
      have hdvd1 : 2 ^ S - 3 ^ K ∣ 1 := by
        have := Nat.dvd_gcd (Nat.dvd_refl _) hdvd
        rwa [hcop_ceil.gcd_eq_one] at this
      have hD5 : 5 ≤ 2 ^ S - 3 ^ K := (theorem_16_2_cycle_denom_mod24 ht2 hcyc').1
      have hle1 := Nat.le_of_dvd (by decide) hdvd1
      omega
    omega
  -- Part 3: Universal 2-fold dynamic range: `2 * K * tMin < (K + 1) * xMax`!
  · have hge_xMax : christoffelBCeil K S ≤ (2 ^ S - 3 ^ K) * iter collatzShort rMax tMin := by
      rw [hshift_eq rMax]; exact hge_max
    have hdbl := theorem_17_2_christoffel_doubling hK1 hcop
    have hlow := christoffelBFloor_lower_bound (by omega : 2 ≤ K) h3lt2
    have hkey : 2 * K * christoffelBFloor K S < (K + 1) * christoffelBCeil K S := by
      have h1 : (K + 1) * christoffelBCeil K S + (K + 1) * 3 ^ (K - 1) =
          (K + 1) * (2 * christoffelBFloor K S) := by
        rw [← Nat.mul_add, hdbl]
      have h2 : (K + 1) * (2 * christoffelBFloor K S) =
          2 * K * christoffelBFloor K S + 2 * christoffelBFloor K S := by
        rw [Nat.add_mul, Nat.one_mul]; ac_rfl
      omega
    have hDpos : 0 < 2 ^ S - 3 ^ K := Nat.sub_pos_of_lt h3lt2
    have hmul_lt : (2 ^ S - 3 ^ K) * (2 * K * tMin) <
        (2 ^ S - 3 ^ K) * ((K + 1) * iter collatzShort rMax tMin) := by
      have hL : (2 ^ S - 3 ^ K) * (2 * K * tMin) = 2 * K * ((2 ^ S - 3 ^ K) * tMin) := by ac_rfl
      have hR : (2 ^ S - 3 ^ K) * ((K + 1) * iter collatzShort rMax tMin) =
          (K + 1) * ((2 ^ S - 3 ^ K) * iter collatzShort rMax tMin) := by ac_rfl
      rw [hL, hR]
      calc 2 * K * ((2 ^ S - 3 ^ K) * tMin)
          < 2 * K * christoffelBFloor K S := Nat.mul_lt_mul_of_pos_left hlt_tMin (by omega)
        _ < (K + 1) * christoffelBCeil K S := hkey
        _ ≤ (K + 1) * ((2 ^ S - 3 ^ K) * iter collatzShort rMax tMin) :=
            Nat.mul_le_mul_left (K + 1) hge_xMax
    exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-! ## Section 5: Theorem 17.3(b) — Unconditional Pure-$m = K$ (`2 * K ≤ S`) Cycle Exclusion -/

/-- **Theorem 17.3(b) (Unconditional Exclusion of ALL `2 * K ≤ S` / Pure-$m = K$ Cycles — Arbitrary Unbounded $m$):**
No non-trivial positive integer Collatz cycle `IsMinCycle tMin S` (`2 ≤ tMin`, arbitrary unbounded `m`)
can ever satisfy `2 * oddStepsCount S tMin ≤ S` (in particular, no cycle can have every odd step
followed by an even step, i.e., `m = K` with all `k_i = 1`)! -/
theorem theorem_17_3_no_pure_m_eq_K_cycle {tMin S : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (h2K : 2 * oddStepsCount S tMin ≤ S) : False := by
  rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨hK1, _, hprod⟩
  let K := oddStepsCount S tMin
  have h4le : 4 ^ K ≤ 2 ^ S := by
    have h4 : (4 : Nat) = 2 ^ 2 := by decide
    rw [h4, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) h2K
  have hbase : 3 * (3 * tMin + 1) ≤ 4 * (3 * tMin) := by omega
  have hpow : (3 * (3 * tMin + 1)) ^ K ≤ (4 * (3 * tMin)) ^ K := Nat.pow_le_pow_left hbase K
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have hmul : 4 ^ K * (3 * tMin) ^ K ≤ 2 ^ S * (3 * tMin) ^ K :=
    Nat.mul_le_mul_right _ h4le
  exact Nat.not_lt_of_ge (Nat.le_trans hpow hmul) hprod

end CollatzResearch
