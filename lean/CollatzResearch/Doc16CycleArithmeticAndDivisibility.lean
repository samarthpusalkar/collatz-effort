import CollatzResearch.Basic
import CollatzResearch.Doc06LatticePhaseErgodicity
import CollatzResearch.Doc09HigherMCycles
import CollatzResearch.Doc12ArbitraryCyclesAndEquivalences
import CollatzResearch.Doc13CertifiedExpAndRecordCycles

/-!
# Monograph 16: Exact Arbitrary-$m$ Cycle Denominator Arithmetic, Gersonides's Twin, Mod-24 Lock & 21.69-Billion-Digit Divisibility Threshold

Formal pure Lean 4 proofs (zero `sorry`, zero `native_decide`, zero custom axioms) of:
- **Theorem 16.1 (Gersonides's Twin `2^S - 3^K = 1` & Universal Shift / Non-Divisibility Laws):**
  (a) Pure-$\mathbb{N}$ zero-axiom proof of Gersonides's Twin (1343):
      `2^S = 3^K + 1 ↔ (K = 0 ∧ S = 1) ∨ (K = 1 ∧ S = 2)`.
  (b) Exact `2`-adic and `3`-adic shift laws:
      - If `x % 2 = 1` and `1 ≤ S`, then `trajShift S x % 2 = 1` (strictly odd!).
      - If `1 ≤ oddStepsCount S x`, then `trajShift S x % 3 ≠ 0` (strictly coprime to `3`!).
  (c) Universal arbitrary-$m$ non-divisibility by `3`: NO element `iter collatzShort j tMin`
      anywhere on ANY non-trivial Collatz cycle `IsMinCycle tMin S` (`2 ≤ tMin`) is divisible by `3`!
- **Theorem 16.2 (Exact Mod-24 Cycle Denominator Lock & `D ≥ 5`):**
  For EVERY non-trivial arbitrary-$m$ Collatz cycle `IsMinCycle tMin S` (`2 ≤ tMin`), letting
  `K = oddStepsCount S tMin` and `D = 2^S - 3^K`:
  1. `5 ≤ D`, `Nat.Coprime D 6`, `D * tMin = trajShift S tMin` (exact divisibility),
  2. Exact mod-8 parity lock: `K % 2 = 1 → D % 8 = 5`, `K % 2 = 0 → D % 8 = 7`,
  3. Exact mod-3 parity lock: `S % 2 = 0 → D % 3 = 1`, `S % 2 = 1 → D % 3 = 2`, and
  4. **Exact Mod-24 Lock:** `D % 24 = 5 ∨ D % 24 = 7 ∨ D % 24 = 13 ∨ D % 24 = 23`!
- **Theorem 16.3 (21.69-Billion-Digit Cycle Denominator Lower Bound):**
  (a) Under `LMN1995_GeneralBound`, EVERY pair `(K, S)` with `2^20 ≤ K` and `3^K < 2^S`
      satisfies **`2^K < 2^S - 3^K`** (exponential denominator growth!).
  (b) Combining with Theorem 13.2(b) (Hercher 2023 under Barina's floor `2^68 ≤ tMin`),
      EVERY non-trivial arbitrary-$m$ Collatz cycle MUST have cycle denominator `D = 2^S - 3^K`
      satisfying **`2^72057431991 < 2^S - 3^K`** (more than **21.69 billion decimal digits**!),
      `D % 24 ∈ {5, 7, 13, 23}`, AND `D ∣ trajShift S tMin`!
-/

namespace CollatzResearch

/-! ## Section 1: Theorem 16.1 — Gersonides's Twin & Arbitrary-Cycle Shift Arithmetic -/

private theorem two_pow_mod3_aux (k : Nat) :
    (k % 2 = 0 → 2 ^ k % 3 = 1) ∧ (k % 2 = 1 → 2 ^ k % 3 = 2) := by
  induction k with
  | zero =>
    constructor
    · intro _; decide
    · intro h; omega
  | succ k ih =>
    constructor
    · intro hev
      have hprev := ih.2 (by omega)
      rw [Nat.pow_succ, Nat.mul_mod, hprev]
    · intro hodd
      have hprev := ih.1 (by omega)
      rw [Nat.pow_succ, Nat.mul_mod, hprev]

private theorem dvd_pow_three_iff {d k : Nat} (hd : d ∣ 3 ^ k) : ∃ j, j ≤ k ∧ d = 3 ^ j := by
  induction k generalizing d with
  | zero =>
    simp at hd
    exact ⟨0, Nat.le_refl 0, hd⟩
  | succ k ih =>
    by_cases h3 : 3 ∣ d
    · rcases h3 with ⟨q, rfl⟩
      have hq : q ∣ 3 ^ k := by
        rcases hd with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        rw [Nat.pow_succ] at hr
        have : 3 * (q * r) = 3 * 3 ^ k := by
          calc 3 * (q * r) = 3 * q * r := (Nat.mul_assoc 3 q r).symm
            _ = 3 ^ k * 3 := hr.symm
            _ = 3 * 3 ^ k := Nat.mul_comm _ _
        exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) this).symm
      rcases ih hq with ⟨j, hjk, rfl⟩
      exact ⟨j + 1, by omega, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · -- 3 ∤ d and d ∣ 3^(k+1) forces d = 1!
      have hcop : Nat.Coprime d 3 := by
        rw [Nat.Coprime]
        have hle3 : Nat.gcd d 3 ≤ 3 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right d 3)
        have hdvd3 : Nat.gcd d 3 ∣ 3 := Nat.gcd_dvd_right d 3
        have hcases : Nat.gcd d 3 = 1 ∨ Nat.gcd d 3 = 3 := by
          rcases hdvd3 with ⟨q, hq⟩
          have hpos : 0 < Nat.gcd d 3 := Nat.gcd_pos_of_pos_right d (by decide)
          have h123 : Nat.gcd d 3 = 1 ∨ Nat.gcd d 3 = 2 ∨ Nat.gcd d 3 = 3 := by omega
          rcases h123 with h1 | h2 | h3'
          · exact Or.inl h1
          · rw [h2] at hq; omega
          · exact Or.inr h3'
        rcases hcases with h1 | h3g
        · exact h1
        · exfalso; apply h3
          have := Nat.gcd_dvd_left d 3
          rw [h3g] at this; exact this
      have hcop_pow : Nat.Coprime d (3 ^ (k + 1)) := hcop.pow_right (k + 1)
      have hd1 : d ∣ 1 := by
        have := Nat.dvd_gcd (Nat.dvd_refl d) hd
        rwa [hcop_pow.gcd_eq_one] at this
      exact ⟨0, Nat.zero_le _, Nat.eq_one_of_dvd_one hd1⟩

/-- **Theorem 16.1(a) (Gersonides's Twin 1343 — Pure-$\mathbb{N}$ Zero-Axiom Proof):**
`2^S = 3^K + 1 ↔ (K = 0 ∧ S = 1) ∨ (K = 1 ∧ S = 2)`! -/
theorem theorem_16_1_gersonides_twin (K S : Nat) :
    2 ^ S = 3 ^ K + 1 ↔ (K = 0 ∧ S = 1) ∨ (K = 1 ∧ S = 2) := by
  constructor
  · intro heq
    by_cases hK0 : K = 0
    · subst hK0
      have h2S : 2 ^ S = 2 := by simpa using heq
      have hS1 : S = 1 := by
        cases S with
        | zero => simp at h2S
        | succ S =>
          cases S with
          | zero => rfl
          | succ S =>
            have hge4 : 4 ≤ 2 ^ (S + 2) := by
              calc 4 = 2 ^ 2 := by decide
                _ ≤ 2 ^ (S + 2) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
      exact Or.inl ⟨rfl, hS1⟩
    · by_cases hK1 : K = 1
      · subst hK1
        have h2S : 2 ^ S = 4 := by simpa using heq
        have hS2 : S = 2 := by
          cases S with
          | zero => simp at h2S
          | succ S =>
            cases S with
            | zero => simp at h2S
            | succ S =>
              cases S with
              | zero => rfl
              | succ S =>
                have hge8 : 8 ≤ 2 ^ (S + 3) := by
                  calc 8 = 2 ^ 3 := by decide
                    _ ≤ 2 ^ (S + 3) := Nat.pow_le_pow_right (by omega) (by omega)
                omega
        exact Or.inr ⟨rfl, hS2⟩
      · exfalso
        have hK2 : 2 ≤ K := by omega
        -- Modulo 3: 2^S = 3^K + 1 ≡ 1 (mod 3), forcing S = 2 * m even!
        have hmod3 : 2 ^ S % 3 = 1 := by
          rw [heq]
          have hK' : K = (K - 1) + 1 := by omega
          rw [hK', Nat.pow_succ]; omega
        have hS_ev : S % 2 = 0 := by
          by_cases hev : S % 2 = 0
          · exact hev
          · have h2 := (two_pow_mod3_aux S).2 (by omega)
            omega
        let m := S / 2
        have hS_eq : S = m * 2 := by omega
        have h2m_pos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
        -- Factor (2^m - 1) * (2^m + 1) = 2^(m*2) - 1 = 3^K!
        have hfac : (2 ^ m - 1) * (2 ^ m + 1) = 3 ^ K := by
          have hmul : (2 ^ m - 1) * (2 ^ m + 1) + 1 = 2 ^ S := by
            rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, hS_eq, Nat.pow_mul, Nat.pow_two]
            have hle : 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.le_mul_of_pos_left _ h2m_pos
            omega
          omega
        rcases dvd_pow_three_iff ⟨2 ^ m + 1, hfac.symm⟩ with ⟨p, _, hp⟩
        rcases dvd_pow_three_iff ⟨2 ^ m - 1, by rw [Nat.mul_comm]; exact hfac.symm⟩ with ⟨q, _, hq⟩
        -- 3^q - 3^p = (2^m + 1) - (2^m - 1) = 2!
        have hdiff : 3 ^ q = 3 ^ p + 2 := by omega
        -- If p ≥ 1, then 3 ∣ 3^p and 3 ∣ 3^q (since q > p ≥ 1), so 3 ∣ 2, contradiction!
        have hp0 : p = 0 := by
          by_cases h0 : p = 0
          · exact h0
          · exfalso
            have hp_pos : 1 ≤ p := by omega
            have hq_pos : 1 ≤ q := by
              by_cases hq0 : q = 0
              · subst hq0; simp at hdiff
              · omega
            have h3p : 3 ^ p % 3 = 0 := by
              have : p = (p - 1) + 1 := by omega
              rw [this, Nat.pow_succ]; omega
            have h3q : 3 ^ q % 3 = 0 := by
              have : q = (q - 1) + 1 := by omega
              rw [this, Nat.pow_succ]; omega
            omega
        subst hp0
        -- Now 2^m - 1 = 1 ⇒ 2^m = 2 ⇒ 2^S = 4 ⇒ 3^K = 3 ⇒ K = 1, contradicting hK2!
        have h2m2 : 2 ^ m = 2 := by simp at hp; omega
        have h2S4 : 2 ^ S = 4 := by
          rw [hS_eq, Nat.pow_mul, h2m2]
        have h3K3 : 3 ^ K = 3 := by omega
        have h3K9 : 9 ≤ 3 ^ K := by
          calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ K := Nat.pow_le_pow_right (by omega) hK2
        omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **Theorem 16.1(b1) (Trajectory Shift Parity Law):**
Whenever `x` is odd and `S ≥ 1`, `trajShift S x` is STRICTLY ODD (`trajShift S x % 2 = 1`)! -/
theorem theorem_16_1_trajShift_odd {x S : Nat} (hodd : x % 2 = 1) (hS : 1 ≤ S) :
    trajShift S x % 2 = 1 := by
  cases S with
  | zero => omega
  | succ S =>
    unfold trajShift
    rw [ite_eq_right (by omega : ¬ x % 2 = 0)]
    have h3odd := pow_three_odd (oddStepsCount S (collatzShort x))
    omega

/-- **Theorem 16.1(b2) (Trajectory Shift 3-Coprimality Law):**
Whenever `1 ≤ oddStepsCount S x`, `trajShift S x` is NEVER divisible by `3` (`trajShift S x % 3 ≠ 0`)! -/
theorem theorem_16_1_trajShift_not_dvd3 :
    ∀ S x, 1 ≤ oddStepsCount S x → trajShift S x % 3 ≠ 0 := by
  intro S
  induction S with
  | zero => intro x hK; simp [oddStepsCount] at hK
  | succ S ih =>
    intro x hK
    unfold trajShift
    by_cases hev : x % 2 = 0
    · simp only [hev, ite_true]
      have hK_rest : 1 ≤ oddStepsCount S (collatzShort x) := by
        unfold oddStepsCount at hK; rw [hev] at hK; omega
      have hrest := ih (collatzShort x) hK_rest
      omega
    · have hodd : x % 2 = 1 := by omega
      simp only [hev, ite_false]
      by_cases hK_rest0 : oddStepsCount S (collatzShort x) = 0
      · -- No odd steps remain after step 0 ⇒ trajShift S (collatzShort x) = 0 and 3^0 = 1!
        have hshift0 : ∀ m y, oddStepsCount m y = 0 → trajShift m y = 0 := by
          intro m
          induction m with
          | zero => intro y _; rfl
          | succ m ihm =>
            intro y h0
            unfold oddStepsCount at h0
            have hy_ev : y % 2 = 0 := by omega
            have hrest0 : oddStepsCount m (collatzShort y) = 0 := by omega
            unfold trajShift
            simp only [hy_ev, ite_true, ihm _ hrest0]
        rw [hK_rest0, hshift0 S (collatzShort x) hK_rest0]
        decide
      · -- At least 1 odd step remains ⇒ 3 ∣ 3^(oddStepsCount S (collatzShort x)), while 3 ∤ 2 * trajShift!
        have hK_rest : 1 ≤ oddStepsCount S (collatzShort x) := by omega
        have hrest := ih (collatzShort x) hK_rest
        have h3dvd : 3 ^ oddStepsCount S (collatzShort x) % 3 = 0 := by
          have h1 : oddStepsCount S (collatzShort x) = (oddStepsCount S (collatzShort x) - 1) + 1 := by
            omega
          rw [h1, Nat.pow_succ]; omega
        omega

/-- **Theorem 16.1(c) (Universal Arbitrary-$m$ Non-Divisibility by $3$):**
On ANY non-trivial Collatz cycle `IsMinCycle tMin S` (`2 ≤ tMin`, arbitrary $m \ge 1$),
NO element `iter collatzShort j tMin` is divisible by `3`! -/
theorem theorem_16_1_arbitrary_cycle_no_mult_of_three {tMin S : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S) (j : Nat) :
    iter collatzShort j tMin % 3 ≠ 0 := by
  -- First show tMin % 3 ≠ 0 from (2^S - 3^K) * tMin = trajShift S tMin and 3 ∤ trajShift S tMin!
  have htMin_ndvd3 : tMin % 3 ≠ 0 := by
    rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨hK1, hlt, _⟩
    have hshift_ndvd3 := theorem_16_1_trajShift_not_dvd3 S tMin hK1
    rcases trajectory_equation S tMin with ⟨htraj, _⟩
    rw [hcyc.2.1] at htraj
    intro h3
    have h3K : 3 ^ oddStepsCount S tMin % 3 = 0 := by
      have : oddStepsCount S tMin = (oddStepsCount S tMin - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hL : (2 ^ S * tMin) % 3 = 0 := by rw [Nat.mul_mod, h3]; simp
    have hR1 : (3 ^ oddStepsCount S tMin * tMin) % 3 = 0 := by rw [Nat.mul_mod, h3]; simp
    have hR : (3 ^ oddStepsCount S tMin * tMin + trajShift S tMin) % 3 = trajShift S tMin % 3 := by
      rw [Nat.add_mod, hR1]; simp
    rw [htraj] at hL
    omega
  -- Now show by induction on j that if y % 3 ≠ 0 then collatzShort y % 3 ≠ 0?
  -- Wait: if y = 5 (≡ 2 mod 3), (3*5+1)/2 = 8 (≡ 2 mod 3); if y = 1 (≡ 1 mod 3), (3*1+1)/2 = 2 (≡ 2 mod 3);
  -- if y is even and 3 ∤ y, then 3 ∤ y / 2! So `3 ∤ y` is FORWARD-INVARIANT under collatzShort!
  have hinv : ∀ y, y % 3 ≠ 0 → collatzShort y % 3 ≠ 0 := by
    intro y hy
    by_cases hev : y % 2 = 0
    · rw [collatzShort_even hev]
      intro hdiv; omega
    · have hodd : y % 2 = 1 := by omega
      rw [collatzShort_odd hodd]
      intro hdiv
      have h2 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
      omega
  induction j with
  | zero => exact htMin_ndvd3
  | succ j ih =>
    rw [iter_succ_right]
    exact hinv _ ih

/-! ## Section 2: Theorem 16.2 — Exact Mod-24 Cycle Denominator Lock & `D ≥ 5` -/

private theorem three_pow_mod8 (k : Nat) :
    (k % 2 = 0 → 3 ^ k % 8 = 1) ∧ (k % 2 = 1 → 3 ^ k % 8 = 3) := by
  induction k with
  | zero =>
    constructor
    · intro _; decide
    · intro h; omega
  | succ k ih =>
    constructor
    · intro hev
      have hprev := ih.2 (by omega)
      rw [Nat.pow_succ, Nat.mul_mod, hprev]
    · intro hodd
      have hprev := ih.1 (by omega)
      rw [Nat.pow_succ, Nat.mul_mod, hprev]

/-- **Theorem 16.2 (Exact Mod-24 Cycle Denominator Lock & `D ≥ 5`):**
For EVERY non-trivial arbitrary-$m$ Collatz cycle `IsMinCycle tMin S` (`2 ≤ tMin`), letting
`K = oddStepsCount S tMin` and `D = 2^S - 3^K`:
1. `5 ≤ D`, `Nat.Coprime D 6`, and `D * tMin = trajShift S tMin`,
2. Exact mod-8 lock: `(K % 2 = 1 → D % 8 = 5) ∧ (K % 2 = 0 → D % 8 = 7)`,
3. Exact mod-3 lock: `(S % 2 = 0 → D % 3 = 1) ∧ (S % 2 = 1 → D % 3 = 2)`, and
4. **Exact Mod-24 Lock:** `D % 24 = 5 ∨ D % 24 = 7 ∨ D % 24 = 13 ∨ D % 24 = 23`! -/
theorem theorem_16_2_cycle_denom_mod24 {tMin S : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S) :
    let K := oddStepsCount S tMin
    let D := 2 ^ S - 3 ^ K
    5 ≤ D ∧
    Nat.Coprime D 6 ∧
    D * tMin = trajShift S tMin ∧
    ((K % 2 = 1 → D % 8 = 5) ∧ (K % 2 = 0 → D % 8 = 7)) ∧
    ((S % 2 = 0 → D % 3 = 1) ∧ (S % 2 = 1 → D % 3 = 2)) ∧
    (D % 24 = 5 ∨ D % 24 = 7 ∨ D % 24 = 13 ∨ D % 24 = 23) := by
  rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨hK1, hlt, _⟩
  rcases theorem_12_1_unconditional_arbitrary_cycle_len_ge_94 ht2 hcyc with ⟨hK94, hS149⟩
  let K := oddStepsCount S tMin
  let D := 2 ^ S - 3 ^ K
  have hadd : D + 3 ^ K = 2 ^ S := Nat.sub_add_cancel (Nat.le_of_lt hlt)
  -- Exact divisibility from Theorem 12.2(a):
  have hodd_tMin : tMin % 2 = 1 := isMinCycle_odd ht2 hcyc
  have hshift_odd := theorem_16_1_trajShift_odd hodd_tMin (by omega : 1 ≤ S)
  have hdiv : D * tMin = trajShift S tMin :=
    ((theorem_12_2_periodic_orbit_divisibility (by omega) (by omega)).mp hcyc.2.1).2
  -- Mod 8: since S ≥ 149 ≥ 3, 8 ∣ 2^S!
  have h2S_mod8 : 2 ^ S % 8 = 0 := by
    have hS3 : S = (S - 3) + 3 := by omega
    rw [hS3, Nat.pow_add]; omega
  have hmod8 : (K % 2 = 1 → D % 8 = 5) ∧ (K % 2 = 0 → D % 8 = 7) := by
    constructor
    · intro hKodd
      have h3K := (three_pow_mod8 K).2 hKodd
      omega
    · intro hKev
      have h3K := (three_pow_mod8 K).1 hKev
      omega
  -- Mod 3: since K ≥ 94 ≥ 1, 3 ∣ 3^K!
  have h3K_mod3 : 3 ^ K % 3 = 0 := by
    have hK' : K = (K - 1) + 1 := by omega
    rw [hK', Nat.pow_succ]; omega
  have hmod3 : (S % 2 = 0 → D % 3 = 1) ∧ (S % 2 = 1 → D % 3 = 2) := by
    constructor
    · intro hSev
      have h2S := (two_pow_mod3_aux S).1 hSev
      omega
    · intro hSodd
      have h2S := (two_pow_mod3_aux S).2 hSodd
      omega
  -- D % 8 ∈ {5, 7} immediately forces 5 ≤ D and D % 2 = 1!
  have hD_mod8_cases : D % 8 = 5 ∨ D % 8 = 7 := by
    by_cases hKev : K % 2 = 0
    · exact Or.inr (hmod8.2 hKev)
    · exact Or.inl (hmod8.1 (by omega))
  have hD_mod3_cases : D % 3 = 1 ∨ D % 3 = 2 := by
    by_cases hSev : S % 2 = 0
    · exact Or.inl (hmod3.1 hSev)
    · exact Or.inr (hmod3.2 (by omega))
  have hD_ge5 : 5 ≤ D := by omega
  have hcop6 : Nat.Coprime D 6 := by
    rw [Nat.Coprime]
    have hgcd_dvd6 : Nat.gcd D 6 ∣ 6 := Nat.gcd_dvd_right D 6
    have hgcd_dvdD : Nat.gcd D 6 ∣ D := Nat.gcd_dvd_left D 6
    have hle6 : Nat.gcd D 6 ≤ 6 := Nat.le_of_dvd (by decide) hgcd_dvd6
    have hpos : 0 < Nat.gcd D 6 := Nat.gcd_pos_of_pos_right D (by decide)
    have hD2 : D % 2 = 1 := by omega
    have hD3 : D % 3 ≠ 0 := by omega
    have hcases : Nat.gcd D 6 = 1 ∨ Nat.gcd D 6 = 2 ∨ Nat.gcd D 6 = 3 ∨ Nat.gcd D 6 = 4 ∨
                  Nat.gcd D 6 = 5 ∨ Nat.gcd D 6 = 6 := by omega
    rcases hcases with h | h | h | h | h | h
    · exact h
    · exfalso; rw [h] at hgcd_dvdD; rcases hgcd_dvdD with ⟨q, hq⟩; omega
    · exfalso; rw [h] at hgcd_dvdD; rcases hgcd_dvdD with ⟨q, hq⟩; omega
    · exfalso; rw [h] at hgcd_dvd6; rcases hgcd_dvd6 with ⟨q, hq⟩; omega
    · exfalso; rw [h] at hgcd_dvd6; rcases hgcd_dvd6 with ⟨q, hq⟩; omega
    · exfalso; rw [h] at hgcd_dvdD; rcases hgcd_dvdD with ⟨q, hq⟩; omega
  have hmod24 : D % 24 = 5 ∨ D % 24 = 7 ∨ D % 24 = 13 ∨ D % 24 = 23 := by omega
  exact ⟨hD_ge5, hcop6, hdiv, hmod8, hmod3, hmod24⟩

/-! ## Section 3: Theorem 16.3 — 21.69-Billion-Digit Cycle Denominator Lower Bound -/

private theorem lmn_lt_half_pow2 : ∀ b, 20 ≤ b → 107 * (b + 3) ^ 2 / 4 + 2 ≤ 2 ^ (b - 1) := by
  intro b hb
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h20 : b + 1 = 20
    · rw [h20]; decide
    · have hih := ih (by omega)
      have hadd : b + 1 + 3 = b + 4 := by omega
      rw [hadd]
      have hsq : (b + 4) ^ 2 ≤ 2 * (b + 3) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add,
            Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have hmul107 : 107 * (b + 4) ^ 2 ≤ 2 * (107 * (b + 3) ^ 2) := by
        calc 107 * (b + 4) ^ 2 ≤ 107 * (2 * (b + 3) ^ 2) := Nat.mul_le_mul_left 107 hsq
          _ = 2 * (107 * (b + 3) ^ 2) := by ac_rfl
      have hpow : 2 ^ (b + 1 - 1) = 2 * 2 ^ (b - 1) := by
        have hsub : b + 1 - 1 = (b - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm]
      omega

/-- **Theorem 16.3(a) (Exponential Lower Bound `2^K < 2^S - 3^K` for ALL `K ≥ 2^20` under LMN 1995):**
Assuming `LMN1995_GeneralBound`, EVERY `(K, S)` with `2^20 ≤ K` and `3^K < 2^S` satisfies
**`2^K < 2^S - 3^K`**! -/
theorem theorem_16_3_exponential_denom_bound (hLMN : LMN1995_GeneralBound)
    {K S : Nat} (hK20 : 2 ^ 20 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    2 ^ K < 2 ^ S - 3 ^ K := by
  have hK2 : 2 ≤ K := Nat.le_trans (by decide : 2 ≤ 2 ^ 20) hK20
  have hlmn := hLMN K S hK2 hlt
  -- Step 1: Show lmnBitBound K + 2 ≤ K / 2 (since Nat.log2 K ≥ 20 ⇒ lmnBitBound K + 2 ≤ 2^(b-1) ≤ K/2)!
  have hb20 : 20 ≤ Nat.log2 K := by
    by_cases hge : 20 ≤ Nat.log2 K
    · exact hge
    · exfalso
      have hK0 : K ≠ 0 := by omega
      have hlt20 : K < 2 ^ 20 := (Nat.log2_lt hK0).mp (by omega)
      omega
  have hlmn_le_half : lmnBitBound K + 2 ≤ K / 2 := by
    have hdom := lmn_lt_half_pow2 (Nat.log2 K) hb20
    have hlmn_eq : lmnBitBound K = 107 * (Nat.log2 K + 3) ^ 2 / 4 := by
      unfold lmnBitBound
      have hmax : max (Nat.log2 K + 3) 21 = Nat.log2 K + 3 := by omega
      simp only [hmax, Nat.pow_two, Nat.mul_assoc]
    have h2b : 2 ^ Nat.log2 K ≤ K := two_pow_log2_le (by omega)
    have h2b_split : 2 * 2 ^ (Nat.log2 K - 1) = 2 ^ Nat.log2 K := by
      have : Nat.log2 K = (Nat.log2 K - 1) + 1 := by omega
      conv => rhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    omega
  -- Step 2: 2^(3 * (K / 2)) ≤ 3^(2 * (K / 2)) ≤ 3^K (since 2^3 = 8 < 9 = 3^2)!
  have hpow_3_2 : 2 ^ (K + lmnBitBound K + 1) < 3 ^ K := by
    have h8lt9 : 2 ^ 3 < 3 ^ 2 := by decide
    have hhalf_pos : 1 ≤ K / 2 := by
      have : 2 ≤ 2 ^ 20 := by decide
      omega
    have hpow_lt : (2 ^ 3) ^ (K / 2) < (3 ^ 2) ^ (K / 2) :=
      Nat.pow_lt_pow_left h8lt9 (by omega)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at hpow_lt
    have hexp1 : K + lmnBitBound K + 1 ≤ 3 * (K / 2) := by omega
    have hexp2 : 2 * (K / 2) ≤ K := by omega
    calc 2 ^ (K + lmnBitBound K + 1)
        ≤ 2 ^ (3 * (K / 2)) := Nat.pow_le_pow_right (by decide : 0 < 2) hexp1
      _ < 3 ^ (2 * (K / 2)) := hpow_lt
      _ ≤ 3 ^ K := Nat.pow_le_pow_right (by decide : 0 < 3) hexp2
  -- Step 3: Combine 2^K * 2^(lmnBitBound K) < 3^K ≤ (2^S - 3^K) * 2^(lmnBitBound K)!
  have hmul_lt : 2 ^ K * 2 ^ lmnBitBound K < (2 ^ S - 3 ^ K) * 2 ^ lmnBitBound K := by
    have hstep1 : 2 ^ K * 2 ^ lmnBitBound K < 2 ^ (K + lmnBitBound K + 1) := by
      rw [← Nat.pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact Nat.lt_of_lt_of_le (Nat.lt_trans hstep1 hpow_3_2) hlmn
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

/-- **Theorem 16.3(b) (21.69-Billion-Digit Cycle Denominator Lower Bound under Barina 2021 + LMN 1995):**
Assuming Barina's (2021) floor `2^68 ≤ tMin` and `LMN1995_GeneralBound` (explicit hypotheses, zero
custom axioms), EVERY non-trivial arbitrary-$m$ Collatz cycle `IsMinCycle tMin S` MUST have
denominator `D = 2^S - 3^K` satisfying:
1. **`2 ^ 72057431991 < 2^S - 3^K`** (a divisor with **> 21.69 billion decimal digits**!),
2. `(2^S - 3^K) % 24 ∈ {5, 7, 13, 23}`, AND
3. `(2^S - 3^K) * tMin = trajShift S tMin`! -/
theorem theorem_16_3_barina_denom_21billion_digits (hLMN : LMN1995_GeneralBound)
    {tMin S : Nat} (hBarina68 : 2 ^ 68 ≤ tMin) (hcyc : IsMinCycle tMin S) :
    let K := oddStepsCount S tMin
    let D := 2 ^ S - 3 ^ K
    2 ^ K_HERCHER < D ∧
    (D % 24 = 5 ∨ D % 24 = 7 ∨ D % 24 = 13 ∨ D % 24 = 23) ∧
    D * tMin = trajShift S tMin := by
  have ht2 : 2 ≤ tMin := Nat.le_trans (by decide : 2 ≤ 2 ^ 68) hBarina68
  rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨_, hlt, _⟩
  rcases theorem_13_2_hercher_arbitrary_cycle_record hBarina68 hcyc with ⟨hK_herch, _, _⟩
  rcases theorem_16_2_cycle_denom_mod24 ht2 hcyc with ⟨_, _, hdiv, _, _, hmod24⟩
  have hK20 : 2 ^ 20 ≤ oddStepsCount S tMin :=
    Nat.le_trans (by decide : 2 ^ 20 ≤ K_HERCHER) hK_herch
  have hexp := theorem_16_3_exponential_denom_bound hLMN hK20 hlt
  have hpow_le : 2 ^ K_HERCHER ≤ 2 ^ oddStepsCount S tMin :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hK_herch
  exact ⟨Nat.lt_of_le_of_lt hpow_le hexp, hmod24, hdiv⟩

end CollatzResearch
