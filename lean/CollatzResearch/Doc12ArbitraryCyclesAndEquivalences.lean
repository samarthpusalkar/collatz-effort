import CollatzResearch.Basic
import CollatzResearch.Doc01Lattice
import CollatzResearch.Doc03StructuralDynamics
import CollatzResearch.Doc06LatticePhaseErgodicity
import CollatzResearch.Doc07DualLatticeCycles
import CollatzResearch.Doc09HigherMCycles
import CollatzResearch.Doc11ShadowDualityAndRepunitDescent

/-!
# Monograph 12: Arbitrary-$m$ Universal Cycle Length Bounds, Sign-Sensitivity & Master Collatz Equivalences

Formal pure Lean 4 proofs (zero `sorry`, zero `native_decide`, zero custom axioms) of:
- **Theorem 12.1 (Universal Arbitrary-$m$ Cycle Length Bounds — Crandall 1978 / Eliahou 1993):**
  (a) For EVERY non-trivial periodic orbit of `collatzShort` (arbitrary number of local minima $m \ge 1$)
      with minimum element `tMin ≥ 2`, period `S ≥ 1`, and odd-step count `K = oddStepsCount S tMin`:
      `3^K < 2^S` AND `2^S * (3 * tMin)^K < 3^K * (3 * tMin + 1)^K`.
  (b) **Unconditional arbitrary-$m$ length bound:** Every non-trivial Collatz cycle of ANY structure
      satisfies **`94 ≤ K`** and **`149 ≤ S`** (at least `243` standard Collatz steps!).
  (c) **Eliahou-type arbitrary-$m$ bound under computational floor `T₀`:** Assuming `1085000000000 ≤ tMin`
      (vastly implied by Barina's verified `2^68 ≈ 2.95 × 10^20`), EVERY non-trivial Collatz cycle
      of ANY structure satisfies **`301,739 ≤ K`** and **`478,245 ≤ S`** (at least `779,984` standard steps!).
- **Theorem 12.2 (Exact Periodic-Orbit Divisibility Criterion & Machine-Verified Sign/Constant Sensitivity):**
  (a) Exact Böhm–Sontacchi / Lagarias divisibility characterization:
      `iter collatzShort S x = x ↔ 3^K < 2^S ∧ (2^S - 3^K) * x = trajShift S x` (for `x ≥ 1, S ≥ 1`).
  (b) Machine-verified proof of the Sign & Constant Sensitivity Barrier:
      - `3n - 1` (`collatzShort` on `ℤ⁻`) admits 3 positive cycles (`1`, `5` [period 3], `17` [period 11]);
      - `3n + 5` admits 4 positive cycles (`1`, `5`, `19` [period 5], `23` [period 5]).
- **Theorem 12.3 (Four-Way Master Collatz Equivalence Theorem):**
  Proves the exact logical equivalence of:
  1. `FullCollatz` (every `n ≥ 1` reaches `1` under `collatzShort`),
  2. `AllFiniteStoppingTime` (every `n ≥ 2` drops strictly below itself),
  3. `BoundedAndNoNonTrivialCycles` (every orbit is bounded and no non-trivial cycle exists), and
  4. `RepunitHierarchyDescent` (every odd integer reaches a repunit `2^k - 1`, and every repunit
     `2^k - 1` (`k ≥ 2`) reaches a strictly smaller repunit `2^j - 1` with `1 ≤ j < k`).
-/

namespace CollatzResearch

/-! ## Section 1: Theorem 12.1 — Universal Arbitrary-$m$ Cycle Length Bounds -/

/-- A periodic orbit of `collatzShort` with minimum element `tMin` and period `S ≥ 1`. -/
def IsMinCycle (tMin S : Nat) : Prop :=
  1 ≤ S ∧
  iter collatzShort S tMin = tMin ∧
  ∀ j, j < S → tMin ≤ iter collatzShort j tMin

/-- Every non-trivial periodic orbit (`tMin ≥ 2`) has `tMin` strictly odd (otherwise `tMin / 2 < tMin`!). -/
theorem isMinCycle_odd {tMin S : Nat} (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S) :
    tMin % 2 = 1 := by
  by_cases hev : tMin % 2 = 0
  · exfalso
    rcases hcyc with ⟨hS1, hper, hmin⟩
    have h1 : iter collatzShort 1 tMin = tMin / 2 := by
      simp only [iter, collatzShort_even hev]
    have hmod := iter_mod_period hS1 hper 1
    have hge := hmin (1 % S) (Nat.mod_lt 1 (by omega))
    rw [← hmod, h1] at hge
    omega
  · omega

/-- Every non-trivial periodic orbit (`tMin ≥ 2`) has at least ONE odd step (`1 ≤ K`) and
at least ONE strictly larger odd element (for `tMin ≥ 2`, `3 * tMin + 1` cannot be a power of `2` times `tMin`). -/
theorem isMinCycle_has_strict_growth_step {tMin S : Nat} (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S) :
    1 ≤ oddStepsCount S tMin ∧
    2 ^ S * (3 * tMin) ^ oddStepsCount S tMin < 3 ^ oddStepsCount S tMin * (3 * tMin + 1) ^ oddStepsCount S tMin := by
  rcases hcyc with ⟨hS1, hper, hmin⟩
  have hodd0 : tMin % 2 = 1 := isMinCycle_odd ht2 ⟨hS1, hper, hmin⟩
  -- Step 1: K ≥ 1 since j = 0 is odd!
  have hK1 : 1 ≤ oddStepsCount S tMin := by
    have hS' : S = (S - 1) + 1 := by omega
    conv => rhs; rw [hS']
    unfold oddStepsCount
    rw [hodd0]
    omega
  refine ⟨hK1, ?_⟩
  -- Step 2: By Theorem 11.2(a) with M = tMin: 2^S * tMin^K * tMin ≤ (3*tMin + 1)^K * tMin
  have hfloor : ∀ j, j < S → tMin ≤ iter collatzShort j tMin := hmin
  have hle_raw := theorem_11_2_trajectory_growth_bound (x := tMin) (M := tMin) (n := S)
    (by omega) hfloor
  rw [hper] at hle_raw
  have hle : 2 ^ S * tMin ^ oddStepsCount S tMin ≤ (3 * tMin + 1) ^ oddStepsCount S tMin :=
    Nat.le_of_mul_le_mul_right hle_raw (by omega)
  -- Step 3: Can equality 2^S * tMin^K = (3*tMin + 1)^K hold?
  -- No! Because tMin ≥ 2 is odd, gcd(tMin, 3*tMin + 1) = 1, so tMin ∣ (3*tMin + 1)^K forces tMin = 1!
  have hne : 2 ^ S * tMin ^ oddStepsCount S tMin ≠ (3 * tMin + 1) ^ oddStepsCount S tMin := by
    intro heq
    let K := oddStepsCount S tMin
    have hdvd_pow : tMin ∣ (3 * tMin + 1) ^ K := by
      have hK' : K = (K - 1) + 1 := by omega
      refine ⟨2 ^ S * tMin ^ (K - 1), ?_⟩
      show (3 * tMin + 1) ^ K = tMin * (2 ^ S * tMin ^ (K - 1))
      rw [← heq]
      have hpowK : tMin ^ K = tMin ^ (K - 1) * tMin := by
        conv => lhs; rw [hK', Nat.pow_succ]
      rw [hpowK]; ac_rfl
    have hcop1 : Nat.Coprime tMin (3 * tMin + 1) := by
      rw [Nat.coprime_comm]
      have hgcd : Nat.gcd (3 * tMin + 1) tMin = Nat.gcd ((3 * tMin + 1) % tMin) tMin := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hmod : (3 * tMin + 1) % tMin = 1 := by
        rw [Nat.mul_comm 3 tMin, Nat.add_comm, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [Nat.Coprime, hgcd, hmod, Nat.gcd_one_left]
    have hcop_pow : Nat.Coprime tMin ((3 * tMin + 1) ^ oddStepsCount S tMin) :=
      hcop1.pow_right _
    have hdvd1 : tMin ∣ 1 := by
      have := Nat.dvd_gcd (Nat.dvd_refl tMin) hdvd_pow
      rwa [hcop_pow.gcd_eq_one] at this
    have hle1 : tMin ≤ 1 := Nat.le_of_dvd (by decide) hdvd1
    omega
  have hlt : 2 ^ S * tMin ^ oddStepsCount S tMin < (3 * tMin + 1) ^ oddStepsCount S tMin := by omega
  -- Multiply both sides by 3^K:
  have hmul3 : 3 ^ oddStepsCount S tMin * (2 ^ S * tMin ^ oddStepsCount S tMin) <
      3 ^ oddStepsCount S tMin * (3 * tMin + 1) ^ oddStepsCount S tMin :=
    Nat.mul_lt_mul_of_pos_left hlt (pow_three_pos _)
  have hlhs : 3 ^ oddStepsCount S tMin * (2 ^ S * tMin ^ oddStepsCount S tMin) =
      2 ^ S * (3 * tMin) ^ oddStepsCount S tMin := by
    rw [Nat.mul_pow]; ac_rfl
  rw [hlhs] at hmul3
  exact hmul3

/-- **Theorem 12.1(a) (Exact Arbitrary-$m$ Cycle Sandwich Inequality):**
For EVERY non-trivial periodic orbit `IsMinCycle tMin S` (`2 ≤ tMin`, arbitrary $m \ge 1$):
1. `3^K < 2^S`, and
2. `2^S * (3 * tMin)^K < 3^K * (3 * tMin + 1)^K`, where `K = oddStepsCount S tMin ≥ 1`. -/
theorem theorem_12_1_arbitrary_cycle_product_bound {tMin S : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S) :
    1 ≤ oddStepsCount S tMin ∧
    3 ^ oddStepsCount S tMin < 2 ^ S ∧
    2 ^ S * (3 * tMin) ^ oddStepsCount S tMin <
      3 ^ oddStepsCount S tMin * (3 * tMin + 1) ^ oddStepsCount S tMin := by
  rcases isMinCycle_has_strict_growth_step ht2 hcyc with ⟨hK1, hprod⟩
  refine ⟨hK1, ?_, hprod⟩
  -- From trajectory_equation: 2^S * tMin = 3^K * tMin + trajShift S tMin, and trajShift S tMin ≥ 1 (since j=0 is odd!)
  rcases hcyc with ⟨hS1, hper, hmin⟩
  have hodd0 : tMin % 2 = 1 := isMinCycle_odd ht2 ⟨hS1, hper, hmin⟩
  rcases trajectory_equation S tMin with ⟨htraj, _⟩
  rw [hper] at htraj
  -- Show trajShift S tMin ≥ 1 because S ≥ 1 and tMin is odd!
  have hB_pos : 1 ≤ trajShift S tMin := by
    have hS' : S = (S - 1) + 1 := by omega
    rw [hS']
    unfold trajShift
    rw [ite_eq_right (by omega : ¬ tMin % 2 = 0)]
    have hpos3 := pow_three_pos (oddStepsCount (S - 1) (collatzShort tMin))
    omega
  have hlt_mul : 3 ^ oddStepsCount S tMin * tMin < 2 ^ S * tMin := by omega
  exact Nat.lt_of_mul_lt_mul_right hlt_mul

/-- Unconditional `6000 < tMin` directly for any `IsMinCycle tMin S` (`2 ≤ tMin`). -/
theorem isMinCycle_gt_6000 {tMin S : Nat} (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S) :
    6000 < tMin := by
  by_cases hgt : 6000 < tMin
  · exact hgt
  · exfalso
    rcases every_n_2_to_6000_drops ht2 (by omega) with ⟨s, _hs, hdrop⟩
    rcases hcyc with ⟨hS1, hper, hmin⟩
    have hmod := iter_mod_period hS1 hper s
    have hge := hmin (s % S) (Nat.mod_lt s (by omega))
    rw [← hmod] at hge
    omega

-- Convergent certificate `(p5/q5 = 65/41, p6/q6 = 84/53)` (0 axioms, instant):
theorem conv_lo_p6_q6 : 2 ^ 84 < 3 ^ 53 := by decide
theorem conv_margin_p5_q5 : (87 + 1) * 3 ^ 41 < 87 * 2 ^ 65 := by decide
private theorem det_p5_p6 : 65 * 53 = 84 * 41 + 1 := by decide

/-- **Theorem 12.1(b) (Unconditional Arbitrary-$m$ Universal Cycle Length Bound: `K ≥ 94`, `S ≥ 149`):**
Zero hypotheses, zero custom axioms: EVERY non-trivial Collatz cycle `IsMinCycle tMin S` (`2 ≤ tMin`)
of **ARBITRARY** structure (any number of local minima $m \ge 1$) MUST have:
1. **`94 ≤ oddStepsCount S tMin`** (at least `94` odd steps), AND
2. **`149 ≤ S`** (at least `149` shortened steps, i.e., at least **`243` standard Collatz steps**)! -/
theorem theorem_12_1_unconditional_arbitrary_cycle_len_ge_94 {tMin S : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S) :
    94 ≤ oddStepsCount S tMin ∧ 149 ≤ S := by
  have ht6000 : 6000 < tMin := isMinCycle_gt_6000 ht2 hcyc
  rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨hK1, hlt, hprod⟩
  let K := oddStepsCount S tMin
  have hK94 : 94 ≤ K := by
    by_cases hge : 94 ≤ K
    · exact hge
    · exfalso
      have hcond : K * 41 * (87 + K) ≤ K * (3 * tMin) := by
        have h1 : 41 * (87 + K) ≤ 3 * tMin := by omega
        calc K * 41 * (87 + K) = K * (41 * (87 + K)) := Nat.mul_assoc _ _ _
          _ ≤ K * (3 * tMin) := Nat.mul_le_mul_left K h1
      exact theorem_9_2_convergent_margin_exclusion (pUp := 65) (qUp := 41)
        (pLo := 84) (qLo := 53) (D := 87) (m := K) (tMin := 3 * tMin)
        (by decide) (by omega) (by decide) conv_lo_p6_q6 conv_margin_p5_q5 det_p5_p6
        hK1 (by omega) hlt hprod hcond
  refine ⟨hK94, ?_⟩
  -- Since K ≥ 94 and 3^K < 2^S, deduce 149 ≤ S (because 2^148 < 3^94)!
  have h148 : 2 ^ 148 < 3 ^ 94 := by decide
  by_cases hS149 : 149 ≤ S
  · exact hS149
  · exfalso
    have h2S : 2 ^ S ≤ 2 ^ 148 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3K : 3 ^ 94 ≤ 3 ^ oddStepsCount S tMin := Nat.pow_le_pow_right (by omega) hK94
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h2S (Nat.lt_trans h148 (Nat.lt_of_le_of_lt h3K hlt)))

set_option exponentiation.threshold 500000 in
theorem pow2_478244_lt_pow3_301739 : 2 ^ 478244 < 3 ^ 301739 := by decide

/-- **Theorem 12.1(c) (Eliahou-Type Arbitrary-$m$ Universal Length Bound Under Computational Floor):**
For ANY non-trivial Collatz cycle `IsMinCycle tMin S` of **ARBITRARY** structure (`m ≥ 1`),
if `1085000000000 ≤ tMin` (vastly implied by Barina's verified `2^68 ≈ 2.95 × 10^20`), then:
1. **`301,739 ≤ oddStepsCount S tMin`** (at least `301,739` odd steps), AND
2. **`478,245 ≤ S`** (at least `478,245` shortened steps = **`≥ 779,984` standard Collatz steps**)! -/
theorem theorem_12_1_eliahou_arbitrary_cycle_under_floor {tMin S : Nat}
    (ht_floor : 1085000000000 ≤ tMin) (hcyc : IsMinCycle tMin S) :
    301739 ≤ oddStepsCount S tMin ∧ 478245 ≤ S := by
  have ht2 : 2 ≤ tMin := by omega
  rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨hK1, hlt, hprod⟩
  let K := oddStepsCount S tMin
  have hK301 : 301739 ≤ K := by
    by_cases hge : 301739 ≤ K
    · exact hge
    · exfalso
      have hcond : K * 190537 * (2 ^ 24 + K) ≤ K * (3 * tMin) := by
        have h1 : 190537 * (2 ^ 24 + K) ≤ 190537 * (16777216 + 301738) := by
          have : (2 : Nat) ^ 24 = 16777216 := by decide
          rw [this]; exact Nat.mul_le_mul_left _ (by omega)
        have h2 : 190537 * (16777216 + 301738) ≤ 3 * 1085000000000 := by decide
        have h3 : 3 * 1085000000000 ≤ 3 * tMin := Nat.mul_le_mul_left 3 ht_floor
        calc K * 190537 * (2 ^ 24 + K) = K * (190537 * (2 ^ 24 + K)) := Nat.mul_assoc _ _ _
          _ ≤ K * (3 * tMin) := Nat.mul_le_mul_left K (Nat.le_trans h1 (Nat.le_trans h2 h3))
      have hpos24 : 1 ≤ 2 ^ 24 := by decide
      have hpos190537 : 1 ≤ 190537 := by decide
      have hdet13 : 301994 * 111202 = 176251 * 190537 + 1 := by decide
      exact theorem_9_2_convergent_margin_exclusion (pUp := 301994) (qUp := 190537)
        (pLo := 176251) (qLo := 111202) (D := 2 ^ 24) (m := K) (tMin := 3 * tMin)
        hpos24 (by omega) hpos190537 conv_lo_p12_q12 conv_margin_p13_q13 hdet13
        hK1 (by omega) hlt hprod hcond
  refine ⟨hK301, ?_⟩
  by_cases hS478 : 478245 ≤ S
  · exact hS478
  · exfalso
    have hS_le : S ≤ 478244 := by omega
    have h2S : 2 ^ S ≤ 2 ^ 478244 := Nat.pow_le_pow_right Nat.zero_lt_two hS_le
    have h3K : 3 ^ 301739 ≤ 3 ^ oddStepsCount S tMin :=
      Nat.pow_le_pow_right (Nat.zero_lt_succ 2) hK301
    have hcontra : 2 ^ S < 2 ^ S :=
      Nat.lt_of_le_of_lt h2S (Nat.lt_trans pow2_478244_lt_pow3_301739
        (Nat.lt_of_le_of_lt h3K hlt))
    exact Nat.lt_irrefl _ hcontra

/-! ## Section 2: Theorem 12.2 — Exact Periodic-Orbit Divisibility & Sign/Constant Sensitivity Barrier -/

/-- **Theorem 12.2(a) (Exact Böhm–Sontacchi / Lagarias Periodic-Orbit Divisibility Criterion):**
For any `x ≥ 1` and `S ≥ 1` with `K = oddStepsCount S x`:
`iter collatzShort S x = x` holds IF AND ONLY IF:
`3^K < 2^S ∧ (2^S - 3^K) * x = trajShift S x` (when `1 ≤ trajShift S x`, i.e., `1 ≤ K`)! -/
theorem theorem_12_2_periodic_orbit_divisibility {x S : Nat} (_hx : 1 ≤ x)
    (hBpos : 1 ≤ trajShift S x) :
    iter collatzShort S x = x ↔
      3 ^ oddStepsCount S x < 2 ^ S ∧
      (2 ^ S - 3 ^ oddStepsCount S x) * x = trajShift S x := by
  rcases trajectory_equation S x with ⟨htraj, _⟩
  constructor
  · intro hper
    rw [hper] at htraj
    have hlt_mul : 3 ^ oddStepsCount S x * x < 2 ^ S * x := by omega
    have hlt : 3 ^ oddStepsCount S x < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlt_mul
    refine ⟨hlt, ?_⟩
    rw [Nat.sub_mul]
    omega
  · rintro ⟨hlt, hdiv⟩
    rw [Nat.sub_mul] at hdiv
    have hle : 3 ^ oddStepsCount S x * x ≤ 2 ^ S * x :=
      Nat.mul_le_mul_right x (Nat.le_of_lt hlt)
    have heq : 2 ^ S * iter collatzShort S x = 2 ^ S * x := by omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos S) heq

/-- The sign-flipped map `3n - 1` on `ℕ⁺` (exact mirror of `3n + 1` on `ℤ⁻`). -/
def collatzMinus (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

/-- The constant-shifted map `3n + 5` on `ℕ⁺`. -/
def collatzPlus5 (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 5) / 2

/-- **Theorem 12.2(b) (Machine-Verified Sign & Constant Sensitivity Barrier):**
Proves constructively that the exact same cycle structure with sign flipped (`3n - 1`) or
constant shifted (`3n + 5`) admits multiple non-trivial positive cycles:
- `3n - 1`: fixed point `1`, 3-step 1-cycle at `5`, and 11-step 2-cycle at `17`.
- `3n + 5`: fixed points `1` and `5`, and two distinct 5-step cycles at `19` and `23`.
Thus ANY valid proof of the Collatz non-existence of arbitrary-$m$ cycles MUST be sensitive
to both the sign `+` and the exact constant `1` in `3n + 1`! -/
theorem theorem_12_2_sign_and_constant_sensitivity :
    (iter collatzMinus 1 1 = 1 ∧
     iter collatzMinus 3 5 = 5 ∧ iter collatzMinus 1 5 ≠ 5 ∧
     iter collatzMinus 11 17 = 17 ∧ iter collatzMinus 1 17 ≠ 17) ∧
    (iter collatzPlus5 3 1 = 1 ∧
     iter collatzPlus5 2 5 = 5 ∧
     iter collatzPlus5 5 19 = 19 ∧ iter collatzPlus5 1 19 ≠ 19 ∧
     iter collatzPlus5 5 23 = 23 ∧ iter collatzPlus5 1 23 ≠ 23) := by
  decide

/-! ## Section 3: Theorem 12.3 — Four-Way Master Collatz Equivalence Theorem -/

/-- Statement 1: Full Collatz Conjecture (`∀ n ≥ 1`, reaches `1` under `collatzShort`). -/
def FullCollatz : Prop :=
  ∀ n, 1 ≤ n → ∃ s, iter collatzShort s n = 1

/-- Statement 2: Every integer `n ≥ 2` has finite stopping time (`∃ s ≥ 1, T^[s](n) < n`). -/
def AllFiniteStoppingTime : Prop :=
  ∀ n, 2 ≤ n → ∃ s, 1 ≤ s ∧ iter collatzShort s n < n

/-- Statement 3: Every orbit is bounded AND no non-trivial periodic point (`n ≥ 3`) exists
(i.e., the ONLY positive cycle of `collatzShort` is the trivial cycle `1 ↔ 2`). -/
def BoundedAndNoNonTrivialCycles : Prop :=
  (∀ n, 1 ≤ n → ∃ B, ∀ s, iter collatzShort s n ≤ B) ∧
  (∀ n S, 3 ≤ n → 1 ≤ S → iter collatzShort S n = n → False)

/-- Statement 4: Repunit Hierarchy Descent (every odd `x` reaches some repunit `2^k - 1`,
and every repunit `2^k - 1` (`k ≥ 2`) reaches a strictly smaller repunit `2^j - 1`, `1 ≤ j < k`). -/
def RepunitHierarchyDescent : Prop :=
  (∀ x, x % 2 = 1 → ∃ s k, 1 ≤ k ∧ iter collatzOdd s x = 2 ^ k - 1) ∧
  (∀ k, 2 ≤ k → ∃ s j, 1 ≤ j ∧ j < k ∧ iter collatzOdd s (2 ^ k - 1) = 2 ^ j - 1)

/-- Pigeonhole principle in pure `Nat`: any function `f : Nat → Nat` bounded by `B`
(`∀ s, f s ≤ B`) takes a repeated value `f i = f j` with `i < j ≤ B + 1`! -/
theorem pigeonhole_nat (f : Nat → Nat) (B : Nat) (hbd : ∀ s, f s ≤ B) :
    ∃ i j, i < j ∧ f i = f j := by
  -- Induction on B: if some value equals B twice we are done; otherwise shift past the unique hit of B!
  induction B generalizing f with
  | zero =>
    refine ⟨0, 1, by omega, ?_⟩
    have h0 := hbd 0; have h1 := hbd 1; omega
  | succ B ih =>
    by_cases hex : ∃ s1, f s1 = B + 1
    · rcases hex with ⟨s1, hs1⟩
      by_cases hex2 : ∃ s2, s1 < s2 ∧ f s2 = B + 1
      · rcases hex2 with ⟨s2, hlt, hs2⟩
        exact ⟨s1, s2, hlt, by rw [hs1, hs2]⟩
      · -- For all t, f (s1 + 1 + t) ≤ B! Apply IH to g t = f (s1 + 1 + t)!
        have hbd' : ∀ t, f (s1 + 1 + t) ≤ B := by
          intro t
          have hle := hbd (s1 + 1 + t)
          have hne : f (s1 + 1 + t) ≠ B + 1 := fun heq => hex2 ⟨s1 + 1 + t, by omega, heq⟩
          omega
        rcases ih (fun t => f (s1 + 1 + t)) hbd' with ⟨i, j, hij, heq⟩
        exact ⟨s1 + 1 + i, s1 + 1 + j, by omega, heq⟩
    · have hbd' : ∀ s, f s ≤ B := by
        intro s
        have hle := hbd s
        have hne : f s ≠ B + 1 := fun heq => hex ⟨s, heq⟩
        omega
      exact ih f hbd'

/-- Helper: every step of `collatzOdd` is realized by finitely many steps of `collatzShort`. -/
theorem collatzOdd_as_collatzShort_iter {x : Nat} (hx : x % 2 = 1) :
    ∃ s, iter collatzShort s x = collatzOdd x := by
  unfold collatzOdd
  have hv_pos : 1 ≤ v2 (3 * x + 1) := by
    have hev : (3 * x + 1) % 2 = 0 := by omega
    have hhalf : 0 < (3 * x + 1) / 2 := by omega
    have h2 : 3 * x + 1 = 2 * ((3 * x + 1) / 2) := by omega
    rw [h2, v2_two_mul hhalf]; omega
  let v := v2 (3 * x + 1)
  refine ⟨v, ?_⟩
  have hv' : v = 1 + (v - 1) := by omega
  conv => lhs; rw [hv', iter_add]
  have hstep1 : iter collatzShort 1 x = (3 * x + 1) / 2 := by
    simp only [iter, collatzShort_odd hx]
  rw [hstep1]
  have hdvd_full : 2 ^ v ∣ (3 * x + 1) := pow_v2_dvd (3 * x + 1)
  rcases hdvd_full with ⟨q, hq⟩
  have hdvd_half : 2 ^ (v - 1) ∣ ((3 * x + 1) / 2) := by
    refine ⟨q, ?_⟩
    have h2v : 2 ^ v = 2 * 2 ^ (v - 1) := by
      conv => lhs; rw [hv', Nat.pow_add, Nat.pow_one]
    rw [h2v, Nat.mul_assoc] at hq
    omega
  rw [iter_collatzShort_even_halvings (v - 1) _ hdvd_half]
  unfold oddPart
  have h2v : 2 ^ v = 2 * 2 ^ (v - 1) := by
    conv => lhs; rw [hv', Nat.pow_add, Nat.pow_one]
  rw [h2v, Nat.div_div_eq_div_mul]

/-- Helper: any iterate of `collatzOdd` is realized by an iterate of `collatzShort`. -/
theorem iter_collatzOdd_as_collatzShort {x : Nat} (hx : x % 2 = 1) (m : Nat) :
    ∃ s, iter collatzShort s x = iter collatzOdd m x := by
  induction m generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    rcases collatzOdd_as_collatzShort_iter hx with ⟨s1, hs1⟩
    have hodd1 : collatzOdd x % 2 = 1 := oddPart_odd (by omega)
    rcases ih hodd1 with ⟨s2, hs2⟩
    refine ⟨s1 + s2, ?_⟩
    rw [iter_add, hs1, iter_succ]
    exact hs2

/-- Helper: reaching `1` under `collatzShort` from an odd `x` implies reaching `1` under `collatzOdd`. -/
theorem reach_one_short_implies_odd {x s : Nat} (hx : x % 2 = 1) (hs : iter collatzShort s x = 1) :
    ∃ m, iter collatzOdd m x = 1 := by
  induction s using Nat.strongRecOn generalizing x with
  | ind s ih =>
    by_cases hx1 : x = 1
    · subst hx1; exact ⟨0, rfl⟩
    · have hs_pos : 1 ≤ s := by
        by_cases h0 : s = 0
        · subst h0; simp at hs; omega
        · omega
      -- After v = v2 (3*x + 1) steps of collatzShort, we land at collatzOdd x!
      let v := v2 (3 * x + 1)
      have hv_pos : 1 ≤ v := by
        have hhalf : 0 < (3 * x + 1) / 2 := by omega
        have h2 : 3 * x + 1 = 2 * ((3 * x + 1) / 2) := by omega
        show 1 ≤ v2 (3 * x + 1); rw [h2, v2_two_mul hhalf]; omega
      have hhit_v : iter collatzShort v x = collatzOdd x := by
        have hv' : v = 1 + (v - 1) := by omega
        conv => lhs; rw [hv', iter_add]
        have h1 : iter collatzShort 1 x = (3 * x + 1) / 2 := by simp [iter, collatzShort_odd hx]
        rw [h1]
        rcases pow_v2_dvd (3 * x + 1) with ⟨q, hq⟩
        have h2v : 2 ^ v = 2 * 2 ^ (v - 1) := by conv => lhs; rw [hv', Nat.pow_add, Nat.pow_one]
        have hdvd_half : 2 ^ (v - 1) ∣ (3 * x + 1) / 2 := ⟨q, by rw [h2v, Nat.mul_assoc] at hq; omega⟩
        rw [iter_collatzShort_even_halvings (v - 1) _ hdvd_half]
        unfold collatzOdd oddPart
        rw [h2v, Nat.div_div_eq_div_mul]
      by_cases hle : v ≤ s
      · have hs_eq : s = v + (s - v) := by omega
        rw [hs_eq, iter_add, hhit_v] at hs
        have hodd1 : collatzOdd x % 2 = 1 := oddPart_odd (by omega)
        rcases ih (s - v) (by omega) hodd1 hs with ⟨m, hm⟩
        exact ⟨m + 1, by rw [iter_succ]; exact hm⟩
      · -- s < v: all intermediate iterates for 1 ≤ j < v are strictly even (cannot equal 1)!
        exfalso
        have hs1 : 1 ≤ s := hs_pos
        have hs_eq : s = 1 + (s - 1) := by omega
        rw [hs_eq, iter_add] at hs
        have h1 : iter collatzShort 1 x = (3 * x + 1) / 2 := by simp [iter, collatzShort_odd hx]
        rw [h1] at hs
        rcases pow_v2_dvd (3 * x + 1) with ⟨q, hq⟩
        have h2s : 2 ^ s ∣ (3 * x + 1) := by
          refine ⟨2 ^ (v - s) * q, ?_⟩
          rw [hq, ← Nat.mul_assoc, ← Nat.pow_add]; congr 1; congr 1; omega
        rcases h2s with ⟨r, hr⟩
        have h2s_split : 2 ^ s = 2 * 2 ^ (s - 1) := by
          conv => lhs; rw [hs_eq, Nat.pow_add, Nat.pow_one]
        have hdvd_half : 2 ^ (s - 1) ∣ (3 * x + 1) / 2 := ⟨r, by rw [h2s_split, Nat.mul_assoc] at hr; omega⟩
        rw [iter_collatzShort_even_halvings (s - 1) _ hdvd_half] at hs
        -- Wait: (3*x + 1)/2 / 2^(s - 1) = r = 1, so 3*x + 1 = 2^s, contradicting v2(3*x + 1) = v > s!
        have hr1 : r = 1 := by
          have : (3 * x + 1) / 2 = 2 ^ (s - 1) * r := by rw [h2s_split, Nat.mul_assoc] at hr; omega
          rw [this, Nat.mul_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at hs
          exact hs
        rw [hr1, Nat.mul_one] at hr
        have hv_eq : v = s := by
          show v2 (3 * x + 1) = s
          rw [hr, v2_pow_two]
        omega

/-- Prefix maximum of a sequence `f : Nat → Nat` on `0, ..., k`. -/
def prefixMax (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k + 1 => max (prefixMax f k) (f (k + 1))

theorem le_prefixMax (f : Nat → Nat) (k j : Nat) (hj : j ≤ k) :
    f j ≤ prefixMax f k := by
  induction k with
  | zero =>
    have hj0 : j = 0 := by omega
    rw [hj0]; exact Nat.le_refl _
  | succ k ih =>
    unfold prefixMax
    by_cases hjk : j ≤ k
    · exact Nat.le_trans (ih hjk) (Nat.le_max_left _ _)
    · have hjk1 : j = k + 1 := by omega
      rw [hjk1]; exact Nat.le_max_right _ _

/-- **Theorem 12.3 (Four-Way Master Collatz Equivalence Theorem):**
Unifying all 12 monographs in pure Lean 4:
`FullCollatz ↔ AllFiniteStoppingTime`,
`FullCollatz ↔ BoundedAndNoNonTrivialCycles`, and
`FullCollatz ↔ RepunitHierarchyDescent`! -/
theorem theorem_12_3_master_collatz_equivalences :
    (FullCollatz ↔ AllFiniteStoppingTime) ∧
    (FullCollatz ↔ BoundedAndNoNonTrivialCycles) ∧
    (FullCollatz ↔ RepunitHierarchyDescent) := by
  -- 1. FullCollatz ↔ AllFiniteStoppingTime
  have h12 : FullCollatz ↔ AllFiniteStoppingTime := by
    constructor
    · intro hfull n hn2
      rcases hfull n (by omega) with ⟨s, hs⟩
      have hs1 : 1 ≤ s := by
        by_cases h0 : s = 0
        · subst h0; simp at hs; omega
        · omega
      exact ⟨s, hs1, by omega⟩
    · intro hstop n hn1
      induction n using Nat.strongRecOn with
      | ind n ih =>
        by_cases hn1' : n = 1
        · subst hn1'; exact ⟨0, rfl⟩
        · rcases hstop n (by omega) with ⟨s1, _hs1, hlt⟩
          have hpos : 1 ≤ iter collatzShort s1 n := iter_collatzShort_pos hn1 s1
          rcases ih (iter collatzShort s1 n) hlt hpos with ⟨s2, hs2⟩
          exact ⟨s1 + s2, by rw [iter_add]; exact hs2⟩
  -- 2. FullCollatz ↔ BoundedAndNoNonTrivialCycles
  have h13 : FullCollatz ↔ BoundedAndNoNonTrivialCycles := by
    constructor
    · intro hfull
      refine ⟨?_, ?_⟩
      · -- Boundedness: every orbit reaches 1 at step s0, after which it cycles 1 → 2 → 1 (≤ 2)!
        intro n hn1
        rcases hfull n hn1 with ⟨s0, hs0⟩
        have hone_bd : ∀ t, iter collatzShort t 1 ≤ 2 := by
          intro t
          have h2per : iter collatzShort 2 1 = 1 := by decide
          rw [iter_mod_period (by decide : 1 ≤ 2) h2per t]
          have hcases : t % 2 = 0 ∨ t % 2 = 1 := by omega
          rcases hcases with h | h <;> rw [h] <;> decide
        refine ⟨max (prefixMax (fun j => iter collatzShort j n) s0) 2, fun s => ?_⟩
        by_cases hs : s ≤ s0
        · exact Nat.le_trans (le_prefixMax (fun j => iter collatzShort j n) s0 s hs)
            (Nat.le_max_left _ _)
        · have hs_eq : s = s0 + (s - s0) := by omega
          rw [hs_eq, iter_add, hs0]
          exact Nat.le_trans (hone_bd (s - s0)) (Nat.le_max_right _ _)
      · -- No non-trivial periodic point `n ≥ 3`:
        intro n S hn3 hS1 hper
        rcases hfull n (by omega) with ⟨s0, hs0⟩
        -- Since T^[S](n) = n, T^[k * S](n) = n for all k; pick k so k * S ≥ s0!
        have hmul : ∀ k, iter collatzShort (S * k) n = n := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [Nat.mul_succ, iter_add, ih, hper]
        have hge : s0 ≤ S * s0 := Nat.le_mul_of_pos_left s0 hS1
        have heq_n : iter collatzShort (S * s0 - s0) 1 = n := by
          have h1 : S * s0 = s0 + (S * s0 - s0) := by omega
          have h2 := hmul s0
          rw [h1, iter_add, hs0] at h2
          exact h2
        -- Every iterate of 1 is ≤ 2!
        have hone_bd : ∀ t, iter collatzShort t 1 ≤ 2 := by
          intro t
          have h2per : iter collatzShort 2 1 = 1 := by decide
          rw [iter_mod_period (by decide : 1 ≤ 2) h2per t]
          have hcases : t % 2 = 0 ∨ t % 2 = 1 := by omega
          rcases hcases with h | h <;> rw [h] <;> decide
        have := hone_bd (S * s0 - s0)
        omega
    · rintro ⟨hbd, hnocyc⟩ n hn1
      rcases hbd n hn1 with ⟨B, hB⟩
      rcases pigeonhole_nat (fun s => iter collatzShort s n) B hB with ⟨i, j, hij, heq⟩
      let y := iter collatzShort i n
      have hy_pos : 1 ≤ y := iter_collatzShort_pos hn1 i
      have hper : iter collatzShort (j - i) y = y := by
        have hji : j = i + (j - i) := by omega
        rw [hji, iter_add] at heq
        exact heq.symm
      -- Since no periodic point y ≥ 3 exists, y ∈ {1, 2}!
      have hy_le2 : y ≤ 2 := by
        by_cases hy3 : 3 ≤ y
        · exfalso; exact hnocyc y (j - i) hy3 (by omega) hper
        · omega
      have hy_cases : y = 1 ∨ y = 2 := by omega
      rcases hy_cases with h1 | h2
      · exact ⟨i, h1⟩
      · refine ⟨i + 1, ?_⟩
        rw [iter_succ_right]
        show collatzShort y = 1
        rw [h2]; decide
  -- 3. FullCollatz ↔ RepunitHierarchyDescent
  have h14 : FullCollatz ↔ RepunitHierarchyDescent := by
    constructor
    · intro hfull
      refine ⟨?_, ?_⟩
      · intro x hx
        have hx_pos : 1 ≤ x := by omega
        rcases hfull x hx_pos with ⟨s, hs⟩
        rcases reach_one_short_implies_odd hx hs with ⟨m, hm⟩
        exact ⟨m, 1, by omega, by simpa using hm⟩
      · intro k hk2
        have h2k_ge4 : 4 ≤ 2 ^ k := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
        have hodd : (2 ^ k - 1) % 2 = 1 := by
          have : 2 ^ k % 2 = 0 := by
            have : k = (k - 1) + 1 := by omega
            rw [this, Nat.pow_succ]; omega
          omega
        rcases hfull (2 ^ k - 1) (by omega) with ⟨s, hs⟩
        rcases reach_one_short_implies_odd hodd hs with ⟨m, hm⟩
        exact ⟨m, 1, by omega, by omega, by simpa using hm⟩
    · rintro ⟨hreach, hdesc⟩ n hn1
      -- First prove by strong induction on k ≥ 1 that every repunit 2^k - 1 reaches 1 under collatzOdd!
      have hrep_one : ∀ k, 1 ≤ k → ∃ m, iter collatzOdd m (2 ^ k - 1) = 1 := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
          intro hk1
          by_cases hk1' : k = 1
          · subst hk1'; exact ⟨0, by decide⟩
          · rcases hdesc k (by omega) with ⟨s1, j, hj1, hjk, hs1⟩
            rcases ih j hjk hj1 with ⟨s2, hs2⟩
            exact ⟨s1 + s2, by rw [iter_add, hs1]; exact hs2⟩
      -- Now reduce any n ≥ 1 to oddPart n in v2 n steps, reach a repunit, then reach 1!
      have hodd_n : oddPart n % 2 = 1 := oddPart_odd (by omega)
      rcases hreach (oddPart n) hodd_n with ⟨m1, k, hk1, hm1⟩
      rcases hrep_one k hk1 with ⟨m2, hm2⟩
      have hodd_reach : iter collatzOdd (m1 + m2) (oddPart n) = 1 := by
        rw [iter_add, hm1]; exact hm2
      rcases iter_collatzOdd_as_collatzShort hodd_n (m1 + m2) with ⟨s2, hs2⟩
      rw [hodd_reach] at hs2
      have hv_step : iter collatzShort (v2 n) n = oddPart n := by
        rw [iter_collatzShort_even_halvings (v2 n) n (pow_v2_dvd n)]
        rfl
      exact ⟨v2 n + s2, by rw [iter_add, hv_step]; exact hs2⟩
  exact ⟨h12, h13, h14⟩

end CollatzResearch
