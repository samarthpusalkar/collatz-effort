import CollatzResearch.Doc31SharpEntropyMultiplicityAndReverseTreeGeometry

/-!
# Monograph 32: Exact Affine Drift Envelope, Floor-Free $2$-Adic Contraction Density, $3$-Adic Reverse-Tree Ergodicity & Peak/Valley Mod-12 Classification

Every theorem in this module is **100% unconditional** in pure zero-Mathlib Lean 4
(ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO LMN, ZERO Barina).

Directly attacking both halves of the remaining intermediate-entropy & arbitrary-$m$ cycle gap
from **Exact Affine Drift Geometry**, **Floor-Free $2$-Adic Measure Theory**, **$3$-Adic LTE Ergodicity**,
and **Exact Peak/Valley Congruence Classification**:

## Main Results

1. **Theorem 32.1 (Exact Affine Drift Envelope, Floor-Free Descent & Universal Cycle Altitude Bounds):**
   - `theorem_32_1_exact_collatz_affine_drift_envelope`:
     Defining the exact parity-determined drift `collatzDrift x L`:
     1. Exact affine identity: `2 ^ L * iter collatzShort L x = 3 ^ K * x + collatzDrift x L`,
     2. Sharp lower envelope: `3 ^ K - 2 ^ K ≤ collatzDrift x L`,
     3. Sharp upper envelope: `collatzDrift x L ≤ 2 ^ (L - K) * (3 ^ K - 2 ^ K)`,
     4. **Floor-Free Strict Descent:** Whenever `3 ^ K < 2 ^ L` and
        `2 ^ (L - K) * (3 ^ K - 2 ^ K) < (2 ^ L - 3 ^ K) * x`, **`iter collatzShort L x < x`**
        holds with **ZERO floor hypothesis on intermediate states**,
     5. **Universal Cycle Altitude Envelope:** On ANY `collatzShort` cycle (`iter collatzShort L x = x`),
        `3 ^ K - 2 ^ K ≤ (2 ^ L - 3 ^ K) * x ≤ 2 ^ (L - K) * (3 ^ K - 2 ^ K)`!

2. **Theorem 32.2 (Floor-Free $2$-Adic Contraction Density with Sharp $2^{-(42/845) L}$ Decay):**
   - `theorem_32_2_floor_free_2adic_contraction_density`:
     1. Exact $2$-adic cylinder invariance: `x % 2 ^ L = y % 2 ^ L → orbitParityMask x L = orbitParityMask y L ∧ shortOddCount x L = shortOddCount y L`,
     2. For every `m ≥ 1`, letting `badResCount` be the number of residue classes `r < 2 ^ (65 * m)` with
        `41 * m ≤ shortOddCount r (65 * m)`:
        **`badResCount ^ 13 * 2 ^ (42 * m) < (2 ^ (65 * m)) ^ 13`** (exponential decay $< 2^{-0.04970 L}$!),
     3. Every good residue class `r < 2 ^ (65 * m)` (`shortOddCount r (65 * m) < 41 * m`) forces
        **floor-free strict descent** `iter collatzShort (65 * m) x < x` for EVERY `x ≡ r (mod 2 ^ (65 * m))`
        above the single-point threshold `2 ^ (65 * m) * 3 ^ (41 * m) < (2 ^ (65 * m) - 3 ^ (41 * m)) * x`!

3. **Theorem 32.3 ($3$-Adic Reverse-Tree Full-Cycle Ergodicity on $4x + 1$ Rays):**
   - `theorem_32_3_reverse_tree_3adic_full_cycle_ergodicity`:
     Along every Syracuse preimage ray `f(z) = 4 * z + 1`:
     1. Exact mod-9 full-cycle ergodicity: `iter f 3 x₀ % 9 = (x₀ + 3) % 9`, `iter f 9 x₀ % 9 = x₀ % 9`,
        and the 9 consecutive residues `iter f k x₀ % 9` (`k < 9`) are **pairwise distinct** (visiting
        every residue mod 9 **exactly once** per 9 steps!),
     2. Exact all-orders $3$-adic periodicity: for EVERY `r ≥ 1`, `3 ^ r ∣ (iter f (3 ^ r) x₀ - x₀)`!

4. **Theorem 32.4 (Exact Peak Mod-12 & Valley Classification on Syracuse Orbits and Cycles):**
   - `theorem_32_4_exact_peak_mod12_and_valley_classification`:
     1. **Zero smaller preimages for $y \equiv 1 \pmod 3$ ($y > 1$):** Every odd `x` with `3 * x + 1 = 2 ^ e * y` satisfies `y < x`,
     2. **Unique smaller preimage for $y \equiv 2 \pmod 3$:** Every odd `x < y` with `3 * x + 1 = 2 ^ e * y` has `e = 1 ∧ x = (2 * y - 1) / 3`,
     3. **Exact Peak Residue Law ($y \equiv 5 \pmod{12}$):** Every odd local maximum `y > 1` (`x < y`, `z < y`) MUST satisfy
        **`y % 12 = 5 ∧ e₁ = 1 ∧ 2 ≤ e₂ ∧ x = (2 * y - 1) / 3`**,
     4. **Exact Valley Residue Law ($y \equiv 7 \text{ or } 11 \pmod{12}$):** Every odd local minimum `y > 1` (`x > y`, `z > y`) MUST satisfy
        **`(y % 12 = 7 ∨ y % 12 = 11) ∧ 2 ≤ e₁ ∧ e₂ = 1`**!
-/

namespace CollatzResearch

/-! ## Section 1: Theorem 32.1 — Exact Affine Drift Envelope & Floor-Free Strict Descent -/

/-- Exact parity-determined affine drift `E(x, L)` satisfying
`2 ^ L * iter collatzShort L x = 3 ^ shortOddCount x L * x + collatzDrift x L`. -/
def collatzDrift (x : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 =>
      if iter collatzShort L x % 2 = 1 then
        3 * collatzDrift x L + 2 ^ L
      else
        collatzDrift x L

private theorem shortOddCount_le (x L : Nat) : shortOddCount x L ≤ L := by
  induction L with
  | zero => simp [shortOddCount]
  | succ L ih =>
    simp only [shortOddCount]
    split <;> omega

private theorem two_pow_le_three_pow (k : Nat) : 2 ^ k ≤ 3 ^ k :=
  Nat.pow_le_pow_left (by decide) k

private theorem iter_collatzShort_step32 (x L : Nat) :
    iter collatzShort (L + 1) x = collatzShort (iter collatzShort L x) := by
  have hgen : ∀ (f : Nat → Nat) (n a : Nat), iter f (n + 1) a = f (iter f n a) := by
    intro f n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      have ha : iter f (n + 1 + 1) a = iter f (n + 1) (f a) := rfl
      have hb : iter f (n + 1) a = iter f n (f a) := rfl
      rw [ha, hb, ih (f a)]
  exact hgen collatzShort L x

private theorem two_mul_collatzShort (y : Nat) :
    2 * collatzShort y = if y % 2 = 1 then 3 * y + 1 else y := by
  unfold collatzShort
  by_cases h : y % 2 = 0
  · simp [h]; omega
  · have h1 : y % 2 = 1 := by omega
    simp [h, h1]; omega

/-- **Theorem 32.1 (Exact Affine Drift Envelope, Floor-Free Strict Descent & Universal Cycle Altitude Bounds —
100% Unconditional!):**
For EVERY `x, L : Nat`, letting `K = shortOddCount x L`:
1. `2 ^ L * iter collatzShort L x = 3 ^ K * x + collatzDrift x L`,
2. `3 ^ K - 2 ^ K ≤ collatzDrift x L`,
3. `collatzDrift x L ≤ 2 ^ (L - K) * (3 ^ K - 2 ^ K)`,
4. **Floor-Free Strict Descent:** If `3 ^ K < 2 ^ L` and `2 ^ (L - K) * (3 ^ K - 2 ^ K) < (2 ^ L - 3 ^ K) * x`,
   then `iter collatzShort L x < x` (NO intermediate floor hypothesis!),
5. **Universal Cycle Altitude Envelope:** If `iter collatzShort L x = x`, then
   `3 ^ K - 2 ^ K ≤ (2 ^ L - 3 ^ K) * x ∧ (2 ^ L - 3 ^ K) * x ≤ 2 ^ (L - K) * (3 ^ K - 2 ^ K)`! -/
theorem theorem_32_1_exact_collatz_affine_drift_envelope (x L : Nat) :
    let K := shortOddCount x L
    (2 ^ L * iter collatzShort L x = 3 ^ K * x + collatzDrift x L) ∧
    (3 ^ K - 2 ^ K ≤ collatzDrift x L) ∧
    (collatzDrift x L ≤ 2 ^ (L - K) * (3 ^ K - 2 ^ K)) ∧
    (3 ^ K < 2 ^ L → 2 ^ (L - K) * (3 ^ K - 2 ^ K) < (2 ^ L - 3 ^ K) * x →
      iter collatzShort L x < x) ∧
    (iter collatzShort L x = x →
      3 ^ K - 2 ^ K ≤ (2 ^ L - 3 ^ K) * x ∧
      (2 ^ L - 3 ^ K) * x ≤ 2 ^ (L - K) * (3 ^ K - 2 ^ K)) := by
  have haff : ∀ n, 2 ^ n * iter collatzShort n x =
      3 ^ shortOddCount x n * x + collatzDrift x n := by
    intro n
    induction n with
    | zero => simp [iter, shortOddCount, collatzDrift]
    | succ n ih =>
      rw [iter_collatzShort_step32]
      have hstep := two_mul_collatzShort (iter collatzShort n x)
      have hmul : 2 ^ (n + 1) * collatzShort (iter collatzShort n x) =
          2 ^ n * (2 * collatzShort (iter collatzShort n x)) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [hmul, hstep]
      simp only [shortOddCount, collatzDrift]
      by_cases ho : iter collatzShort n x % 2 = 1
      · simp only [ho, ite_true]
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_succ]
        have h3 : 2 ^ n * (3 * iter collatzShort n x) = 3 * (2 ^ n * iter collatzShort n x) := by ac_rfl
        rw [h3, ih, Nat.mul_add]
        have h3p : 3 * (3 ^ shortOddCount x n * x) = 3 ^ shortOddCount x n * 3 * x := by ac_rfl
        omega
      · simp only [ho, ite_false]
        exact ih
  have hlow : ∀ n, 3 ^ shortOddCount x n - 2 ^ shortOddCount x n ≤ collatzDrift x n := by
    intro n
    induction n with
    | zero => simp [shortOddCount, collatzDrift]
    | succ n ih =>
      simp only [shortOddCount, collatzDrift]
      by_cases ho : iter collatzShort n x % 2 = 1
      · simp only [ho, ite_true]
        have hKle : shortOddCount x n ≤ n := shortOddCount_le x n
        have h2le : 2 ^ shortOddCount x n ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hKle
        have h23 : 2 ^ shortOddCount x n ≤ 3 ^ shortOddCount x n := two_pow_le_three_pow _
        rw [Nat.pow_succ, Nat.pow_succ]
        omega
      · simp only [ho, ite_false]
        exact ih
  have hhigh : ∀ n, collatzDrift x n ≤
      2 ^ (n - shortOddCount x n) * (3 ^ shortOddCount x n - 2 ^ shortOddCount x n) := by
    intro n
    induction n with
    | zero => simp [shortOddCount, collatzDrift]
    | succ n ih =>
      simp only [shortOddCount, collatzDrift]
      have hKle : shortOddCount x n ≤ n := shortOddCount_le x n
      have h23 : 2 ^ shortOddCount x n ≤ 3 ^ shortOddCount x n := two_pow_le_three_pow _
      by_cases ho : iter collatzShort n x % 2 = 1
      · simp only [ho, ite_true]
        have hsub : n + 1 - (shortOddCount x n + 1) = n - shortOddCount x n := by omega
        rw [hsub]
        have h2n : 2 ^ n = 2 ^ (n - shortOddCount x n) * 2 ^ shortOddCount x n := by
          rw [← Nat.pow_add]; congr 1; omega
        have h3mul : 3 * collatzDrift x n ≤
            3 * (2 ^ (n - shortOddCount x n) * (3 ^ shortOddCount x n - 2 ^ shortOddCount x n)) :=
          Nat.mul_le_mul_left 3 ih
        have hident : 3 * (2 ^ (n - shortOddCount x n) * (3 ^ shortOddCount x n - 2 ^ shortOddCount x n)) +
            2 ^ n = 2 ^ (n - shortOddCount x n) * (3 ^ (shortOddCount x n + 1) - 2 ^ (shortOddCount x n + 1)) := by
          rw [h2n, Nat.pow_succ, Nat.pow_succ]
          have h1 : 3 * (2 ^ (n - shortOddCount x n) * (3 ^ shortOddCount x n - 2 ^ shortOddCount x n)) =
              2 ^ (n - shortOddCount x n) * (3 * (3 ^ shortOddCount x n - 2 ^ shortOddCount x n)) := by ac_rfl
          rw [h1, ← Nat.mul_add]
          congr 1
          omega
        omega
      · simp only [ho, ite_false, Nat.add_zero]
        have hsub : n + 1 - shortOddCount x n = (n - shortOddCount x n) + 1 := by omega
        rw [hsub, Nat.pow_succ]
        have hle2 : 2 ^ (n - shortOddCount x n) * (3 ^ shortOddCount x n - 2 ^ shortOddCount x n) ≤
            2 ^ (n - shortOddCount x n) * 2 * (3 ^ shortOddCount x n - 2 ^ shortOddCount x n) := by
          have : 2 ^ (n - shortOddCount x n) ≤ 2 ^ (n - shortOddCount x n) * 2 := by omega
          exact Nat.mul_le_mul_right _ this
        exact Nat.le_trans ih hle2
  intro K
  have h1 := haff L
  have h2 := hlow L
  have h3 := hhigh L
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro h32 hthresh
    have hmul : 2 ^ L * iter collatzShort L x < 2 ^ L * x := by
      have hdiff : (2 ^ L - 3 ^ K) * x + 3 ^ K * x = 2 ^ L * x := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt h32)]
      dsimp only [K] at hthresh hdiff h3
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  · intro hcyc
    rw [hcyc] at h1
    have hdiff : (2 ^ L - 3 ^ K) * x = collatzDrift x L := by
      by_cases hle : 3 ^ K ≤ 2 ^ L
      · have hsum : (2 ^ L - 3 ^ K) * x + 3 ^ K * x = 2 ^ L * x := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hle]
        dsimp only [K] at hsum ⊢
        omega
      · have hgt : 2 ^ L < 3 ^ K := by omega
        by_cases hx0 : x = 0
        · subst hx0; simp at h1 ⊢; exact h1
        · have : 2 ^ L * x < 3 ^ K * x := Nat.mul_lt_mul_of_pos_right hgt (by omega)
          dsimp only [K] at this
          omega
    rw [hdiff]
    exact ⟨h2, h3⟩

/-! ## Section 2: Theorem 32.2 — Floor-Free $2$-Adic Contraction Density ($2^{-(42/845)L}$ Decay) -/

private theorem collatzShort_mod_pow2 (x y n : Nat) (h : x % 2 ^ (n + 1) = y % 2 ^ (n + 1)) :
    collatzShort x % 2 ^ n = collatzShort y % 2 ^ n := by
  have hmod2 : x % 2 = y % 2 := by
    have h2 : 2 ∣ 2 ^ (n + 1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    have hx : (x % 2 ^ (n + 1)) % 2 = x % 2 := Nat.mod_mod_of_dvd x h2
    have hy : (y % 2 ^ (n + 1)) % 2 = y % 2 := Nat.mod_mod_of_dvd y h2
    omega
  unfold collatzShort
  by_cases he : x % 2 = 0
  · have hey : y % 2 = 0 := by omega
    simp only [he, hey, ite_true]
    have hdiv : ∀ a, (a / 2) % 2 ^ n = ((a % 2 ^ (n + 1)) / 2) % 2 ^ n := by
      intro a
      have hq : a = 2 ^ (n + 1) * (a / 2 ^ (n + 1)) + a % 2 ^ (n + 1) := (Nat.div_add_mod a _).symm
      have ha : a = 2 * (2 ^ n * (a / 2 ^ (n + 1))) + a % 2 ^ (n + 1) := by
        conv => lhs; rw [hq]
        rw [Nat.pow_succ]
        have : 2 ^ n * 2 * (a / (2 ^ n * 2)) = 2 * (2 ^ n * (a / (2 ^ n * 2))) := by ac_rfl
        omega
      conv => lhs; rw [ha, Nat.mul_add_div (by decide : 0 < 2), Nat.mul_add_mod]
    rw [hdiv x, hdiv y, h]
  · have hey : ¬ (y % 2 = 0) := by omega
    have ho : x % 2 = 1 := by omega
    have hoy : y % 2 = 1 := by omega
    simp only [he, hey, ite_false]
    have hdiv : ∀ a, a % 2 = 1 → (3 * a + 1) / 2 % 2 ^ n = (3 * (a % 2 ^ (n + 1)) + 1) / 2 % 2 ^ n := by
      intro a ha
      have hq : a = 2 ^ (n + 1) * (a / 2 ^ (n + 1)) + a % 2 ^ (n + 1) := (Nat.div_add_mod a _).symm
      have h3a : 3 * a + 1 = 2 * (3 * 2 ^ n * (a / 2 ^ (n + 1))) + (3 * (a % 2 ^ (n + 1)) + 1) := by
        conv => lhs; rw [hq]
        rw [Nat.pow_succ]
        have : 3 * (2 ^ n * 2 * (a / (2 ^ n * 2)) + a % (2 ^ n * 2)) + 1 =
            2 * (3 * 2 ^ n * (a / (2 ^ n * 2))) + (3 * (a % (2 ^ n * 2)) + 1) := by
          rw [Nat.mul_add]
          have : 3 * (2 ^ n * 2 * (a / (2 ^ n * 2))) = 2 * (3 * 2 ^ n * (a / (2 ^ n * 2))) := by ac_rfl
          omega
        exact this
      rw [h3a, Nat.mul_add_div (by decide : 0 < 2)]
      have hmul : 3 * 2 ^ n * (a / 2 ^ (n + 1)) = 2 ^ n * (3 * (a / 2 ^ (n + 1))) := by ac_rfl
      rw [hmul, Nat.mul_add_mod]
    rw [hdiv x ho, hdiv y hoy, h]

private theorem iter_collatzShort_mod_pow2 (L : Nat) :
    ∀ k x y, x % 2 ^ (k + L) = y % 2 ^ (k + L) →
      iter collatzShort k x % 2 ^ L = iter collatzShort k y % 2 ^ L := by
  intro k
  induction k with
  | zero =>
    intro x y h
    simp only [iter, Nat.zero_add] at h ⊢
    exact h
  | succ k ih =>
    intro x y h
    have hx : iter collatzShort (k + 1) x = iter collatzShort k (collatzShort x) := rfl
    have hy : iter collatzShort (k + 1) y = iter collatzShort k (collatzShort y) := rfl
    rw [hx, hy]
    apply ih
    apply collatzShort_mod_pow2
    have hkl : k + 1 + L = (k + L) + 1 := by omega
    rw [← hkl]
    exact h

private theorem parity_congruence_mod_pow2 (L x y : Nat) (h : x % 2 ^ L = y % 2 ^ L) :
    orbitParityMask x L = orbitParityMask y L ∧ shortOddCount x L = shortOddCount y L := by
  have hbit : ∀ t, t < L → iter collatzShort t x % 2 = iter collatzShort t y % 2 := by
    intro t ht
    have hdiv : 2 ^ (t + 1) ∣ 2 ^ L := Nat.pow_dvd_pow 2 (by omega)
    have hsub : x % 2 ^ (t + 1) = y % 2 ^ (t + 1) := by
      have hx := Nat.mod_mod_of_dvd x hdiv
      have hy := Nat.mod_mod_of_dvd y hdiv
      rw [← hx, h, hy]
    have hmod := iter_collatzShort_mod_pow2 1 t x y hsub
    simpa [Nat.pow_one] using hmod
  have hmask : ∀ k, k ≤ L → orbitParityMask x k = orbitParityMask y k ∧ shortOddCount x k = shortOddCount y k := by
    intro k hk
    induction k with
    | zero => simp [orbitParityMask, shortOddCount]
    | succ k ih =>
      have ⟨hm, hc⟩ := ih (by omega)
      have hb := hbit k (by omega)
      simp [orbitParityMask, shortOddCount, hm, hc, hb]
  exact hmask L (Nat.le_refl L)

private theorem orbitParityMask_injective_range (L : Nat) :
    ∀ i j, i < 2 ^ L → j < 2 ^ L →
      orbitParityMask i L = orbitParityMask j L → i = j := by
  intro i j hi hj hmask
  -- Use `theorem_27_2_universal_pq_itinerary_injective`? Or prove directly in 25 lines by induction on L!
  induction L generalizing i j with
  | zero => simp at hi hj; omega
  | succ L ih =>
    have hbit0 : i % 2 = j % 2 := by
      -- Bit 0 of `orbitParityMask x (L + 1)` is `x % 2`!
      have hmod2_mask : ∀ x n, 1 ≤ n → orbitParityMask x n % 2 = x % 2 := by
        intro x n hn
        induction n with
        | zero => omega
        | succ n ihn =>
          cases n with
          | zero => simp [orbitParityMask, iter]
          | succ n' =>
            have h1 : orbitParityMask x (n' + 1 + 1) =
                orbitParityMask x (n' + 1) + (iter collatzShort (n' + 1) x % 2) * 2 ^ (n' + 1) := rfl
            have hmul : (iter collatzShort (n' + 1) x % 2) * 2 ^ (n' + 1) =
                2 * ((iter collatzShort (n' + 1) x % 2) * 2 ^ n') := by
              rw [Nat.pow_succ]; ac_rfl
            rw [h1, hmul, Nat.add_mul_mod_self_left]
            exact ihn (by omega)
      have hi0 := hmod2_mask i (L + 1) (by omega)
      have hj0 := hmod2_mask j (L + 1) (by omega)
      omega
    have hshift : ∀ x n, orbitParityMask x (n + 1) = x % 2 + 2 * orbitParityMask (collatzShort x) n := by
      intro x n
      induction n with
      | zero => simp [orbitParityMask, iter]
      | succ n ihn =>
        have h1 : orbitParityMask x (n + 1 + 1) =
            orbitParityMask x (n + 1) + (iter collatzShort (n + 1) x % 2) * 2 ^ (n + 1) := rfl
        have h2 : orbitParityMask (collatzShort x) (n + 1) =
            orbitParityMask (collatzShort x) n + (iter collatzShort n (collatzShort x) % 2) * 2 ^ n := rfl
        have hstep : iter collatzShort (n + 1) x = iter collatzShort n (collatzShort x) := rfl
        rw [h1, h2, ihn, hstep, Nat.pow_succ, Nat.mul_add]
        have hmul : 2 * ((iter collatzShort n (collatzShort x) % 2) * 2 ^ n) =
            (iter collatzShort n (collatzShort x) % 2) * (2 ^ n * 2) := by ac_rfl
        omega
    rw [hshift i L, hshift j L, hbit0] at hmask
    have hnext_mask : orbitParityMask (collatzShort i) L = orbitParityMask (collatzShort j) L := by omega
    have hci_mod : collatzShort i % 2 ^ L = collatzShort j % 2 ^ L := by
      have h1 := (parity_congruence_mod_pow2 L (collatzShort i) (collatzShort i % 2 ^ L) (by simp)).1
      have h2 := (parity_congruence_mod_pow2 L (collatzShort j) (collatzShort j % 2 ^ L) (by simp)).1
      exact ih (collatzShort i % 2 ^ L) (collatzShort j % 2 ^ L)
        (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        (by rw [← h1, hnext_mask, h2])
    -- Now recover `i = j` from `i % 2 = j % 2` and `collatzShort i % 2^L = collatzShort j % 2^L`!
    unfold collatzShort at hci_mod
    by_cases he : i % 2 = 0
    · have hej : j % 2 = 0 := by omega
      simp only [he, hej, ite_true] at hci_mod
      have hi_div : i / 2 < 2 ^ L := by rw [Nat.pow_succ] at hi; omega
      have hj_div : j / 2 < 2 ^ L := by rw [Nat.pow_succ] at hj; omega
      rw [Nat.mod_eq_of_lt hi_div, Nat.mod_eq_of_lt hj_div] at hci_mod
      omega
    · have hej : ¬ (j % 2 = 0) := by omega
      have ho : i % 2 = 1 := by omega
      have hoj : j % 2 = 1 := by omega
      simp only [he, hej, ite_false] at hci_mod
      have h3mod : (3 * i + 1) % 2 ^ (L + 1) = (3 * j + 1) % 2 ^ (L + 1) := by
        have hq : ∀ a, a % 2 = 1 → (3 * a + 1) % 2 ^ (L + 1) = 2 * ((3 * a + 1) / 2 % 2 ^ L) := by
          intro a ha
          have h2a : 3 * a + 1 = 2 * ((3 * a + 1) / 2) := by omega
          conv => lhs; rw [h2a]
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, Nat.mul_mod_mul_left]
        rw [hq i ho, hq j hoj, hci_mod]
      -- Since `gcd(3, 2^(L+1)) = 1`, `3 * i + 1 ≡ 3 * j + 1 (mod 2^(L+1))` and `i, j < 2^(L+1)` implies `i = j`!
      by_cases hle : j ≤ i
      · have hd : 2 ^ (L + 1) ∣ (3 * i + 1) - (3 * j + 1) := by
          have h1 := Nat.div_add_mod (3 * i + 1) (2 ^ (L + 1))
          have h2 := Nat.div_add_mod (3 * j + 1) (2 ^ (L + 1))
          refine ⟨(3 * i + 1) / 2 ^ (L + 1) - (3 * j + 1) / 2 ^ (L + 1), ?_⟩
          have hdiv : (3 * j + 1) / 2 ^ (L + 1) ≤ (3 * i + 1) / 2 ^ (L + 1) :=
            Nat.div_le_div_right (by omega)
          rw [Nat.mul_sub]
          omega
        have hsub : (3 * i + 1) - (3 * j + 1) = 3 * (i - j) := by omega
        rw [hsub] at hd
        have hcop : Nat.Coprime (2 ^ (L + 1)) 3 :=
          Nat.Coprime.pow_left (L + 1) (by decide : Nat.Coprime 2 3)
        have hdij : 2 ^ (L + 1) ∣ (i - j) := hcop.dvd_of_dvd_mul_left hd
        rcases hdij with ⟨q, hq⟩
        cases q with
        | zero => simp at hq; omega
        | succ q' =>
          have : 2 ^ (L + 1) ≤ i - j := by rw [hq, Nat.mul_succ]; omega
          omega
      · have hd : 2 ^ (L + 1) ∣ (3 * j + 1) - (3 * i + 1) := by
          have h1 := Nat.div_add_mod (3 * i + 1) (2 ^ (L + 1))
          have h2 := Nat.div_add_mod (3 * j + 1) (2 ^ (L + 1))
          refine ⟨(3 * j + 1) / 2 ^ (L + 1) - (3 * i + 1) / 2 ^ (L + 1), ?_⟩
          have hdiv : (3 * i + 1) / 2 ^ (L + 1) ≤ (3 * j + 1) / 2 ^ (L + 1) :=
            Nat.div_le_div_right (by omega)
          rw [Nat.mul_sub]
          omega
        have hsub : (3 * j + 1) - (3 * i + 1) = 3 * (j - i) := by omega
        rw [hsub] at hd
        have hcop : Nat.Coprime (2 ^ (L + 1)) 3 :=
          Nat.Coprime.pow_left (L + 1) (by decide : Nat.Coprime 2 3)
        have hdij : 2 ^ (L + 1) ∣ (j - i) := hcop.dvd_of_dvd_mul_left hd
        rcases hdij with ⟨q, hq⟩
        cases q with
        | zero => simp at hq; omega
        | succ q' =>
          have : 2 ^ (L + 1) ≤ j - i := by rw [hq, Nat.mul_succ]; omega
          omega

private def maskPop32 (m : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => maskPop32 (m / 2) L + (m % 2)

private theorem maskPop32_le (m L : Nat) : maskPop32 m L ≤ L := by
  induction L generalizing m with
  | zero => simp [maskPop32]
  | succ L ih =>
    simp only [maskPop32]
    have h1 := ih (m / 2)
    have h2 : m % 2 ≤ 1 := by omega
    omega

private theorem orbitParityMask_lt32 (y L : Nat) : orbitParityMask y L < 2 ^ L := by
  induction L with
  | zero => simp [orbitParityMask]
  | succ L ih =>
    simp only [orbitParityMask, Nat.pow_succ]
    have hbit : iter collatzShort L y % 2 ≤ 1 := by omega
    have hmul : (iter collatzShort L y % 2) * 2 ^ L ≤ 2 ^ L := by
      calc (iter collatzShort L y % 2) * 2 ^ L ≤ 1 * 2 ^ L := Nat.mul_le_mul_right _ hbit
        _ = 2 ^ L := Nat.one_mul _
    omega

private theorem maskPop32_orbitParityMask (y L : Nat) :
    maskPop32 (orbitParityMask y L) L = shortOddCount y L := by
  have haux : ∀ k, ∀ m, m < 2 ^ k → ∀ b, b < 2 →
      maskPop32 (m + b * 2 ^ k) (k + 1) = maskPop32 m k + b := by
    intro k
    induction k with
    | zero =>
      intro m hm b hb
      have hm0 : m = 0 := by simp at hm; omega
      subst hm0; simp [maskPop32, Nat.mod_eq_of_lt hb]
    | succ k ih =>
      intro m hm b hb
      have hdiv : (m + b * 2 ^ (k + 1)) / 2 = m / 2 + b * 2 ^ k := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      have hmod : (m + b * 2 ^ (k + 1)) % 2 = m % 2 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      have hm_div : m / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hm; omega
      have h1 : maskPop32 (m + b * 2 ^ (k + 1)) (k + 1 + 1) =
          maskPop32 ((m + b * 2 ^ (k + 1)) / 2) (k + 1) + (m + b * 2 ^ (k + 1)) % 2 := rfl
      have h2 : maskPop32 m (k + 1) = maskPop32 (m / 2) k + m % 2 := rfl
      rw [h1, h2, hdiv, hmod, ih (m / 2) hm_div b hb]; omega
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [orbitParityMask, shortOddCount]
    have hbit : iter collatzShort L y % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [haux L (orbitParityMask y L) (orbitParityMask_lt32 y L) (iter collatzShort L y % 2) hbit, ih]
    by_cases h1 : iter collatzShort L y % 2 = 1
    · simp only [h1, ite_true]
    · simp only [h1, ite_false]; omega

private theorem sum_homog_maskPop32 (a b L : Nat) :
    ((List.range (2 ^ L)).map (fun m => a ^ maskPop32 m L * b ^ (L - maskPop32 m L))).sum =
      (a + b) ^ L := by
  induction L with
  | zero => simp [maskPop32]
  | succ L ih =>
    have hsplit : ∀ k,
        ((List.range (2 * k)).map (fun m => a ^ maskPop32 m (L + 1) * b ^ (L + 1 - maskPop32 m (L + 1)))).sum =
          ((List.range k).map (fun q =>
            a ^ maskPop32 (2 * q) (L + 1) * b ^ (L + 1 - maskPop32 (2 * q) (L + 1)) +
            a ^ maskPop32 (2 * q + 1) (L + 1) * b ^ (L + 1 - maskPop32 (2 * q + 1) (L + 1)))).sum := by
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
        have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2k, List.range_succ, List.range_succ, List.map_append, List.map_append,
            List.sum_append, List.sum_append, ihk]
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        omega
    have h2L : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2L, hsplit (2 ^ L)]
    have haux : ∀ k,
        ((List.range k).map (fun q =>
          a ^ maskPop32 (2 * q) (L + 1) * b ^ (L + 1 - maskPop32 (2 * q) (L + 1)) +
          a ^ maskPop32 (2 * q + 1) (L + 1) * b ^ (L + 1 - maskPop32 (2 * q + 1) (L + 1)))).sum =
        (a + b) * ((List.range k).map (fun q => a ^ maskPop32 q L * b ^ (L - maskPop32 q L))).sum := by
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.map_append,
            List.sum_append, List.sum_append, ihk, Nat.mul_add]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        congr 1
        have hev : maskPop32 (2 * k) (L + 1) = maskPop32 k L := by
          simp only [maskPop32, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_mod_right, Nat.add_zero]
        have hodd : maskPop32 (2 * k + 1) (L + 1) = maskPop32 k L + 1 := by
          simp only [maskPop32]
          have hd : (2 * k + 1) / 2 = k := by omega
          have hm : (2 * k + 1) % 2 = 1 := by omega
          rw [hd, hm]
        have hle : maskPop32 k L ≤ L := maskPop32_le k L
        have hsub1 : L + 1 - maskPop32 k L = (L - maskPop32 k L) + 1 := by omega
        have hsub2 : L + 1 - (maskPop32 k L + 1) = L - maskPop32 k L := by omega
        rw [hev, hodd, hsub1, hsub2, Nat.pow_succ, Nat.pow_succ]
        have ht1 : a ^ maskPop32 k L * (b ^ (L - maskPop32 k L) * b) =
            b * (a ^ maskPop32 k L * b ^ (L - maskPop32 k L)) := by ac_rfl
        have ht2 : a ^ maskPop32 k L * a * b ^ (L - maskPop32 k L) =
            a * (a ^ maskPop32 k L * b ^ (L - maskPop32 k L)) := by ac_rfl
        rw [ht1, ht2, Nat.add_mul, Nat.add_comm]
    rw [haux (2 ^ L), ih, Nat.pow_succ, Nat.mul_comm]

private theorem sum_nodup_subset_le32 (f : Nat → Nat) :
    ∀ (l : List Nat) (N : Nat),
      l.Nodup → (∀ x ∈ l, x < N) →
      (l.map f).sum ≤ ((List.range N).map f).sum := by
  intro l N hnd hlt
  induction N generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons x xs => exfalso; have := hlt x (by simp); omega
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases hmem : N ∈ l
    · have hfilt : ∀ (xs : List Nat), xs.Nodup → N ∈ xs →
          (xs.map f).sum = ((xs.filter (fun x => x != N)).map f).sum + f N := by
        intro xs hnd' hm'
        induction xs with
        | nil => simp at hm'
        | cons y ys ihy =>
          rw [List.nodup_cons] at hnd'
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases hyN : y = N
          · subst hyN
            have hnot : ∀ z ∈ ys, (z != y) = true := by
              intro z hz; simp only [bne_iff_ne, ne_eq]
              intro hzy; subst hzy; exact hnd'.1 hz
            have hfeq : ys.filter (fun x => x != y) = ys := List.filter_eq_self.mpr hnot
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hfeq]; omega
          · have hne : (y != N) = true := by simp [hyN]
            have hm_ys : N ∈ ys := by
              cases hm' with
              | head => exact absurd rfl hyN
              | tail _ h => exact h
            simp only [hne, ↓reduceIte, List.map_cons, List.sum_cons]
            rw [ihy hnd'.2 hm_ys]; omega
      rw [hfilt l hnd hmem]
      have hnd_f : (l.filter (fun x => x != N)).Nodup := hnd.filter _
      have hlt_f : ∀ x ∈ l.filter (fun x => x != N), x < N := by
        intro x hx
        rw [List.mem_filter] at hx
        have h1 := hlt x hx.1
        have h2 : x ≠ N := by simpa using hx.2
        omega
      have hle := ih (l.filter (fun x => x != N)) hnd_f hlt_f
      omega
    · have hlt' : ∀ x ∈ l, x < N := by
        intro x hx
        have h1 := hlt x hx
        have h2 : x ≠ N := fun h => hmem (h ▸ hx)
        omega
      have hle := ih l hnd hlt'
      omega

private theorem homog_weight_mono32 (a b L K₀ K : Nat) (hab : b ≤ a) (hK₀ : K₀ ≤ K) (hKL : K ≤ L) :
    a ^ K₀ * b ^ (L - K₀) ≤ a ^ K * b ^ (L - K) := by
  have hpow_a : a ^ K = a ^ K₀ * a ^ (K - K₀) := by rw [← Nat.pow_add]; congr 1; omega
  have hpow_b : b ^ (L - K₀) = b ^ (K - K₀) * b ^ (L - K) := by rw [← Nat.pow_add]; congr 1; omega
  have hba : b ^ (K - K₀) ≤ a ^ (K - K₀) := Nat.pow_le_pow_left hab _
  calc a ^ K₀ * b ^ (L - K₀)
      = a ^ K₀ * (b ^ (K - K₀) * b ^ (L - K)) := by rw [hpow_b]
    _ = (a ^ K₀ * b ^ (L - K)) * b ^ (K - K₀) := by ac_rfl
    _ ≤ (a ^ K₀ * b ^ (L - K)) * a ^ (K - K₀) := Nat.mul_le_mul_left _ hba
    _ = (a ^ K₀ * a ^ (K - K₀)) * b ^ (L - K) := by ac_rfl
    _ = a ^ K * b ^ (L - K) := by rw [hpow_a]

/-- **Theorem 32.2 (Floor-Free $2$-Adic Contraction Density with Sharp $2^{-(42/845) L}$ Decay —
100% Unconditional!):**
1. **Exact $2$-Adic Cylinder Invariance:** `x % 2 ^ L = y % 2 ^ L` implies identical `orbitParityMask`
   and `shortOddCount` of length `L`.
2. **Exponentially Small Non-Contracting Residue Fraction:** For every `m ≥ 1`, letting `badResCount`
   count residue classes `r < 2 ^ (65 * m)` with `41 * m ≤ shortOddCount r (65 * m)`:
   **`badResCount ^ 13 * 2 ^ (42 * m) < (2 ^ (65 * m)) ^ 13`**
   (fraction `< 2 ^ (-(42 / 845) * L) ≈ 2 ^ (-0.04970 * L)`!).
3. **Floor-Free Strict Descent on Every Good Cylinder:** For every `r < 2 ^ (65 * m)` with
   `shortOddCount r (65 * m) < 41 * m` and EVERY `x` with `x % 2 ^ (65 * m) = r` and
   `2 ^ (65 * m) * 3 ^ (41 * m) < (2 ^ (65 * m) - 3 ^ (41 * m)) * x`,
   **`iter collatzShort (65 * m) x < x`** holds with ZERO intermediate floor hypothesis! -/
theorem theorem_32_2_floor_free_2adic_contraction_density :
    (∀ L x y, x % 2 ^ L = y % 2 ^ L →
      orbitParityMask x L = orbitParityMask y L ∧ shortOddCount x L = shortOddCount y L) ∧
    (∀ m, 1 ≤ m →
      let badResCount := ((List.range (2 ^ (65 * m))).filter (fun r => decide (41 * m ≤ shortOddCount r (65 * m)))).length
      badResCount ^ 13 * 2 ^ (42 * m) < (2 ^ (65 * m)) ^ 13) ∧
    (∀ m r x, 1 ≤ m → shortOddCount r (65 * m) < 41 * m → x % 2 ^ (65 * m) = r % 2 ^ (65 * m) →
      2 ^ (65 * m) * 3 ^ (41 * m) < (2 ^ (65 * m) - 3 ^ (41 * m)) * x →
      iter collatzShort (65 * m) x < x) := by
  have hlift : ∀ (A B k : Nat), 1 ≤ k → A < B → A ^ k < B ^ k := by
    intro A B k hk hAB
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hAB
      | succ k' =>
        have hlt := ih (by omega)
        rw [Nat.pow_succ, Nat.pow_succ]
        calc A ^ (k' + 1) * A ≤ A ^ (k' + 1) * B := Nat.mul_le_mul_left _ (by omega)
          _ < B ^ (k' + 1) * B := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  refine ⟨parity_congruence_mod_pow2, ?_, ?_⟩
  · intro m hm badResCount
    let L := 65 * m
    let idxs := (List.range (2 ^ L)).filter (fun r => decide (41 * m ≤ shortOddCount r L))
    let masks := idxs.map (fun r => orbitParityMask r L)
    have hnd_idxs : idxs.Nodup := (List.nodup_range).filter _
    have hnd_masks : masks.Nodup := by
      have haux : ∀ (l : List Nat), l.Nodup → (∀ r ∈ l, r < 2 ^ L) →
          (l.map (fun r => orbitParityMask r L)).Nodup := by
        intro l hnd hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2 (fun r hr => hl r (List.mem_cons_of_mem x hr))⟩
          intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨y, hy, heq⟩
          have hxy := orbitParityMask_injective_range L y x (hl y (List.mem_cons_of_mem x hy)) (hl x List.mem_cons_self) heq
          subst hxy; exact hnd.1 hy
      exact haux idxs hnd_idxs (fun r hr => List.mem_range.mp (List.mem_filter.mp hr).1)
    have hlt_masks : ∀ mask ∈ masks, mask < 2 ^ L := by
      intro mask hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨r, _, rfl⟩
      exact orbitParityMask_lt32 r L
    have hsub := sum_nodup_subset_le32
      (fun mask => 41 ^ maskPop32 mask L * 24 ^ (L - maskPop32 mask L)) masks (2 ^ L) hnd_masks hlt_masks
    rw [sum_homog_maskPop32] at hsub
    have hadd41 : 41 + 24 = 65 := by decide
    have hsub65 : L - 41 * m = 24 * m := by dsimp only [L]; omega
    rw [hadd41] at hsub
    have hlb : ∀ (l : List Nat),
        (∀ r ∈ l, 41 * m ≤ shortOddCount r L) →
        l.length * (41 ^ (41 * m) * 24 ^ (24 * m)) ≤
          ((l.map (fun r => orbitParityMask r L)).map
            (fun mask => 41 ^ maskPop32 mask L * 24 ^ (L - maskPop32 mask L))).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
        have hxK : 41 * m ≤ shortOddCount x L := hl x List.mem_cons_self
        have hpop : maskPop32 (orbitParityMask x L) L = shortOddCount x L := maskPop32_orbitParityMask x L
        have hleL : shortOddCount x L ≤ L := shortOddCount_le x L
        have hterm : 41 ^ (41 * m) * 24 ^ (24 * m) ≤
            41 ^ maskPop32 (orbitParityMask x L) L * 24 ^ (L - maskPop32 (orbitParityMask x L) L) := by
          rw [hpop, ← hsub65]
          exact homog_weight_mono32 41 24 L (41 * m) _ (by decide) hxK hleL
        have htail := ih (fun r hr => hl r (List.mem_cons_of_mem x hr))
        omega
    have hbound : badResCount * (41 ^ (41 * m) * 24 ^ (24 * m)) ≤ 65 ^ (65 * m) :=
      Nat.le_trans (hlb idxs (fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2)) hsub
    have h13 : (badResCount * (41 ^ (41 * m) * 24 ^ (24 * m))) ^ 13 ≤ (65 ^ (65 * m)) ^ 13 :=
      Nat.pow_le_pow_left hbound 13
    rw [Nat.mul_pow] at h13
    have hpow3 : ∀ (a b c d : Nat), ((a ^ b) ^ c) ^ d = (a ^ (b * d)) ^ c := fun a b c d => by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ac_rfl
    have h2_803 : 2 ^ 803 = (2 ^ 64) ^ 12 * 2 ^ 35 := by
      have hmul2 : ∀ (x y z : Nat), (2 ^ x) ^ y * 2 ^ z = 2 ^ (x * y + z) := fun x y z => by
        rw [← Nat.pow_mul, ← Nat.pow_add]
      exact (hmul2 64 12 35).symm
    have hbase_eval : (65 ^ 65) ^ 13 < ((2 ^ 64) ^ 12 * 2 ^ 35) * (41 ^ 41 * 24 ^ 24) ^ 13 := by decide
    have hbase : (65 ^ 65) ^ 13 < 2 ^ 803 * (41 ^ 41 * 24 ^ 24) ^ 13 := by
      rw [h2_803]; exact hbase_eval
    have hbasem : ((65 ^ 65) ^ 13) ^ m < (2 ^ 803 * (41 ^ 41 * 24 ^ 24) ^ 13) ^ m :=
      hlift _ _ m hm hbase
    have hlhs : ((65 ^ 65) ^ 13) ^ m = (65 ^ (65 * m)) ^ 13 := hpow3 65 65 13 m
    have hrhs : (2 ^ 803 * (41 ^ 41 * 24 ^ 24) ^ 13) ^ m =
        2 ^ (803 * m) * (41 ^ (41 * m) * 24 ^ (24 * m)) ^ 13 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,
          hpow3 41 41 13 m, hpow3 24 24 13 m]
    rw [hlhs, hrhs] at hbasem
    have hlt_bad : badResCount ^ 13 * (41 ^ (41 * m) * 24 ^ (24 * m)) ^ 13 <
        2 ^ (803 * m) * (41 ^ (41 * m) * 24 ^ (24 * m)) ^ 13 :=
      Nat.lt_of_le_of_lt h13 hbasem
    have hbad_lt_803 : badResCount ^ 13 < 2 ^ (803 * m) := Nat.lt_of_mul_lt_mul_right hlt_bad
    have h2_845 : 2 ^ (803 * m) * 2 ^ (42 * m) = (2 ^ (65 * m)) ^ 13 := by
      have hpow_am : ∀ (a b c d : Nat), a + b = c * d →
          2 ^ (a * m) * 2 ^ (b * m) = (2 ^ (c * m)) ^ d := fun a b c d h => by
        rw [← Nat.pow_add, ← Nat.pow_mul]
        exact congrArg (2 ^ ·) (by
          calc a * m + b * m = (a + b) * m := (Nat.add_mul a b m).symm
            _ = (c * d) * m := by rw [h]
            _ = c * m * d := by ac_rfl)
      exact hpow_am 803 42 65 13 (by decide)
    have hpos42 : 0 < 2 ^ (42 * m) := Nat.pow_pos (by decide)
    calc badResCount ^ 13 * 2 ^ (42 * m)
        < 2 ^ (803 * m) * 2 ^ (42 * m) := Nat.mul_lt_mul_of_pos_right hbad_lt_803 hpos42
      _ = (2 ^ (65 * m)) ^ 13 := h2_845
  · intro m r x hm hKlt hmod hthresh
    have hKeq : shortOddCount x (65 * m) = shortOddCount r (65 * m) :=
      (parity_congruence_mod_pow2 (65 * m) x r hmod).2
    let K := shortOddCount x (65 * m)
    have hK_lt : K < 41 * m := by dsimp only [K]; omega
    have h341 : 3 ^ 41 < 2 ^ 65 := by decide
    have h341m : 3 ^ (41 * m) < 2 ^ (65 * m) := by
      have h := hlift (3 ^ 41) (2 ^ 65) m hm h341
      rw [← Nat.pow_mul, ← Nat.pow_mul] at h
      exact h
    have h3K_le : 3 ^ K ≤ 3 ^ (41 * m) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3K_lt : 3 ^ K < 2 ^ (65 * m) := Nat.lt_of_le_of_lt h3K_le h341m
    have h1 : 2 ^ (65 * m - K) * (3 ^ K - 2 ^ K) ≤ 2 ^ (65 * m) * 3 ^ (41 * m) := by
      have ha : 2 ^ (65 * m - K) ≤ 2 ^ (65 * m) := Nat.pow_le_pow_right (by decide) (by omega)
      have hb : 3 ^ K - 2 ^ K ≤ 3 ^ (41 * m) := Nat.le_trans (Nat.sub_le _ _) h3K_le
      exact Nat.mul_le_mul ha hb
    have h2 : (2 ^ (65 * m) - 3 ^ (41 * m)) * x ≤ (2 ^ (65 * m) - 3 ^ K) * x :=
      Nat.mul_le_mul_right x (by omega)
    have h3 : 2 ^ (65 * m - K) * (3 ^ K - 2 ^ K) < (2 ^ (65 * m) - 3 ^ K) * x :=
      Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le hthresh h2)
    exact (theorem_32_1_exact_collatz_affine_drift_envelope x (65 * m)).2.2.2.1 h3K_lt h3

/-! ## Section 3: Theorem 32.3 — $3$-Adic Reverse-Tree Full-Cycle Ergodicity -/

private theorem iter_fourXPlusOne_step32 (x₀ k : Nat) :
    iter (fun z => 4 * z + 1) (k + 1) x₀ = 4 * iter (fun z => 4 * z + 1) k x₀ + 1 := by
  have hgen : ∀ (f : Nat → Nat) (n a : Nat), iter f (n + 1) a = f (iter f n a) := by
    intro f n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      have ha : iter f (n + 1 + 1) a = iter f (n + 1) (f a) := rfl
      have hb : iter f (n + 1) a = iter f n (f a) := rfl
      rw [ha, hb, ih (f a)]
  exact hgen (fun z => 4 * z + 1) k x₀

private theorem four_pow_three_pow_mod (r : Nat) : 4 ^ (3 ^ r) % 3 ^ (r + 1) = 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hpos : 1 ≤ 3 ^ (r + 1) := Nat.one_le_pow (r + 1) 3 (by decide)
    have hq : 4 ^ (3 ^ r) = 3 ^ (r + 1) * (4 ^ (3 ^ r) / 3 ^ (r + 1)) + 1 := by
      have h := (Nat.div_add_mod (4 ^ (3 ^ r)) (3 ^ (r + 1))).symm
      rw [ih] at h; exact h
    let A := 3 ^ (r + 1)
    let t := 4 ^ (3 ^ r) / 3 ^ (r + 1)
    have hcube : 4 ^ (3 ^ (r + 1)) = (A * t + 1) ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_mul]
      have : 4 ^ (3 ^ r) = A * t + 1 := hq
      rw [this]
    -- `(A * t + 1)^3 = (3 * A) * (A^2 * t^3 / 3 + A * t^2 + t) + 1`
    have hexp : (A * t + 1) ^ 3 = 3 * A * (t + A * t * t) + A * A * A * t * t * t + 1 := by
      have h3 : ∀ z, z ^ 3 = z * z * z := fun z => by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
      rw [h3]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have hc1 : A * t * (A * t) * (A * t) = A * A * A * t * t * t := by ac_rfl
      have hc2 : A * t * (A * t) = A * (A * t * t) := by ac_rfl
      have hm1 : 3 * A * (A * t * t) = 3 * (A * (A * t * t)) := Nat.mul_assoc 3 A _
      have hm2 : 3 * A * t = 3 * (A * t) := Nat.mul_assoc 3 A t
      rw [hc1, hc2, hm1, hm2]
      omega
    have h3A : 3 ^ (r + 1 + 1) = 3 * A := by
      dsimp only [A]; rw [Nat.pow_succ, Nat.mul_comm]
    have hA3 : 3 * A ∣ A * A * A * t * t * t := by
      have h3dvdA : 3 ∣ A := by
        dsimp only [A]; rw [Nat.pow_succ]; exact Nat.dvd_mul_left 3 _
      rcases h3dvdA with ⟨B, hB⟩
      refine ⟨B * A * t * t * t, ?_⟩
      calc A * A * A * t * t * t = (3 * B) * A * A * t * t * t := by rw [← hB]
        _ = 3 * A * (B * A * t * t * t) := by ac_rfl
    rcases hA3 with ⟨Q, hQ⟩
    rw [hcube, hexp, hQ, h3A]
    have hcomb : 3 * A * (t + A * t * t) + 3 * A * Q + 1 =
        3 * A * (t + A * t * t + Q) + 1 := by rw [← Nat.mul_add]
    rw [hcomb, Nat.mul_add_mod]
    have hgt1 : 1 < 3 * A := by
      have : 1 ≤ A := hpos
      omega
    exact Nat.mod_eq_of_lt hgt1

/-- **Theorem 32.3 ($3$-Adic Reverse-Tree Full-Cycle Ergodicity on $4x + 1$ Rays —
100% Unconditional!):**
Along every Syracuse preimage ray `f(z) = 4 * z + 1`:
1. `iter f 3 x₀ % 9 = (x₀ + 3) % 9`,
2. `iter f 9 x₀ % 9 = x₀ % 9`,
3. The 9 consecutive residues `iter f k x₀ % 9` (`k < 9`) are **pairwise distinct**
   (every residue class mod 9 appears **EXACTLY ONCE** in every 9 consecutive preimages!),
4. **All-Orders $3$-Adic Periodicity:** For EVERY `r ≥ 1`, `3 ^ r ∣ (iter f (3 ^ r) x₀ - x₀)`! -/
theorem theorem_32_3_reverse_tree_3adic_full_cycle_ergodicity (x₀ : Nat) :
    (iter (fun z => 4 * z + 1) 3 x₀ % 9 = (x₀ + 3) % 9) ∧
    (iter (fun z => 4 * z + 1) 9 x₀ % 9 = x₀ % 9) ∧
    (∀ i j, i < 9 → j < 9 →
      iter (fun z => 4 * z + 1) i x₀ % 9 = iter (fun z => 4 * z + 1) j x₀ % 9 → i = j) ∧
    (∀ r, 1 ≤ r → 3 ^ r ∣ (iter (fun z => 4 * z + 1) (3 ^ r) x₀ - x₀)) := by
  have h3 : iter (fun z => 4 * z + 1) 3 x₀ % 9 = (x₀ + 3) % 9 := by
    simp only [iter]
    omega
  have h9 : iter (fun z => 4 * z + 1) 9 x₀ % 9 = x₀ % 9 := by
    simp only [iter]
    omega
  have hdist : ∀ i j, i < 9 → j < 9 →
      iter (fun z => 4 * z + 1) i x₀ % 9 = iter (fun z => 4 * z + 1) j x₀ % 9 → i = j := by
    intro i j hi hj heq
    have hcases : ∀ k, k < 9 →
        (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) := by
      intro k hk; omega
    rcases hcases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hcases j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (simp only [iter] at heq; omega)
  refine ⟨h3, h9, hdist, ?_⟩
  intro r _
  have hcoal := (theorem_30_4_four_x_plus_one_coalescence_and_cycle_exclusion).1 x₀ (3 ^ r)
  have h4mod := four_pow_three_pow_mod r
  have h4pos : 1 ≤ 4 ^ (3 ^ r) := Nat.one_le_pow _ 4 (by decide)
  have hdvd : 3 ^ (r + 1) ∣ (4 ^ (3 ^ r) - 1) := by
    have h := (Nat.div_add_mod (4 ^ (3 ^ r)) (3 ^ (r + 1))).symm
    rw [h4mod] at h
    refine ⟨4 ^ (3 ^ r) / 3 ^ (r + 1), ?_⟩
    omega
  rcases hdvd with ⟨q, hq⟩
  have hdiff : 3 * (iter (fun z => 4 * z + 1) (3 ^ r) x₀ - x₀) = (4 ^ (3 ^ r) - 1) * (3 * x₀ + 1) := by
    have hle : x₀ ≤ iter (fun z => 4 * z + 1) (3 ^ r) x₀ := by
      have : 3 * x₀ + 1 ≤ 4 ^ (3 ^ r) * (3 * x₀ + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hmul : (4 ^ (3 ^ r) - 1) * (3 * x₀ + 1) + (3 * x₀ + 1) = 4 ^ (3 ^ r) * (3 * x₀ + 1) := by
      have h1 : (4 ^ (3 ^ r) - 1 + 1) * (3 * x₀ + 1) = 4 ^ (3 ^ r) * (3 * x₀ + 1) := by
        rw [Nat.sub_add_cancel h4pos]
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    omega
  rw [hq, Nat.pow_succ] at hdiff
  refine ⟨q * (3 * x₀ + 1), ?_⟩
  have h3eq : 3 * (iter (fun z => 4 * z + 1) (3 ^ r) x₀ - x₀) = 3 * (3 ^ r * (q * (3 * x₀ + 1))) := by
    rw [hdiff]; ac_rfl
  omega

/-! ## Section 4: Theorem 32.4 — Exact Peak Mod-12 & Valley Classification -/

/-- **Theorem 32.4 (Exact Peak Mod-12 & Valley Classification on Odd Syracuse Orbits & Cycles —
100% Unconditional!):**
1. **Zero Smaller Preimages for $y \equiv 1 \pmod 3$ ($y > 1$):** Every odd `x` with `3 * x + 1 = 2 ^ e * y`
   satisfies `y < x` (every arrival at `y > 1, y ≡ 1 (mod 3)` is a strict descent!).
2. **Unique Smaller Preimage for $y \equiv 2 \pmod 3$:** Every odd `x < y` with `3 * x + 1 = 2 ^ e * y`
   MUST have `e = 1 ∧ x = (2 * y - 1) / 3`.
3. **Exact Peak Residue Law ($y \equiv 5 \pmod{12}$):** Every odd local maximum `y > 1`
   (`x < y`, `z < y`, `3 * x + 1 = 2 ^ e₁ * y`, `3 * y + 1 = 2 ^ e₂ * z`) MUST satisfy:
   **`y % 12 = 5 ∧ e₁ = 1 ∧ 2 ≤ e₂ ∧ x = (2 * y - 1) / 3`**!
4. **Exact Valley Residue Law ($y \equiv 7 \text{ or } 11 \pmod{12}$):** Every odd local minimum `y > 1`
   (`y < x`, `y < z`, `3 * x + 1 = 2 ^ e₁ * y`, `3 * y + 1 = 2 ^ e₂ * z`) MUST satisfy:
   **`(y % 12 = 7 ∨ y % 12 = 11) ∧ 2 ≤ e₁ ∧ e₂ = 1`**! -/
theorem theorem_32_4_exact_peak_mod12_and_valley_classification :
    (∀ y x e, 1 < y → y % 2 = 1 → y % 3 = 1 → x % 2 = 1 → 3 * x + 1 = 2 ^ e * y → y < x) ∧
    (∀ y x e, y % 2 = 1 → y % 3 = 2 → x % 2 = 1 → 3 * x + 1 = 2 ^ e * y → x < y →
      e = 1 ∧ x = (2 * y - 1) / 3) ∧
    (∀ x y z e₁ e₂, 1 < y → x % 2 = 1 → y % 2 = 1 → z % 2 = 1 →
      3 * x + 1 = 2 ^ e₁ * y → 3 * y + 1 = 2 ^ e₂ * z → x < y → z < y →
      y % 12 = 5 ∧ e₁ = 1 ∧ 2 ≤ e₂ ∧ x = (2 * y - 1) / 3) ∧
    (∀ x y z e₁ e₂, 1 < y → x % 2 = 1 → y % 2 = 1 → z % 2 = 1 →
      3 * x + 1 = 2 ^ e₁ * y → 3 * y + 1 = 2 ^ e₂ * z → y < x → y < z →
      (y % 12 = 7 ∨ y % 12 = 11) ∧ 2 ≤ e₁ ∧ e₂ = 1) := by
  have hbij := theorem_31_4_complete_syracuse_preimage_bijection_and_cycle_dead_leaf_exclusion
  have h1 : ∀ y x e, 1 < y → y % 2 = 1 → y % 3 = 1 → x % 2 = 1 → 3 * x + 1 = 2 ^ e * y → y < x := by
    intro y x e hy1 hy2 hy3 hx2 heq
    have ⟨_, he2, _⟩ := hbij.2.1 y x e hy2 hy3 hx2 heq
    have h4le : 4 ≤ 2 ^ e := by
      have : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he2
      simpa using this
    have hmul : 4 * y ≤ 2 ^ e * y := Nat.mul_le_mul_right y h4le
    omega
  have h2 : ∀ y x e, y % 2 = 1 → y % 3 = 2 → x % 2 = 1 → 3 * x + 1 = 2 ^ e * y → x < y →
      e = 1 ∧ x = (2 * y - 1) / 3 := by
    intro y x e hy2 hy3 hx2 heq hxy
    have ⟨he_odd, _⟩ := hbij.2.2 y x e hy2 hy3 hx2 heq
    have he1 : e = 1 := by
      by_cases hgt : 3 ≤ e
      · have h8 : 8 ≤ 2 ^ e := by
          have : 2 ^ 3 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hgt
          simpa using this
        have hmul : 8 * y ≤ 2 ^ e * y := Nat.mul_le_mul_right y h8
        omega
      · omega
    subst he1
    simp only [Nat.pow_one] at heq
    exact ⟨rfl, by omega⟩
  refine ⟨h1, h2, ?_, ?_⟩
  · intro x y z e₁ e₂ hy1 hx2 hy2 hz2 heq1 heq2 hxy hzy
    have hy_ne0 : y % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ y := Nat.dvd_of_mod_eq_zero h0
      rcases hd with ⟨q, hq⟩
      rw [hq] at heq1
      have : 2 ^ e₁ * (3 * q) = 3 * (2 ^ e₁ * q) := by ac_rfl
      omega
    have hy_ne1 : y % 3 ≠ 1 := by
      intro h1m
      have := h1 y x e₁ hy1 hy2 h1m hx2 heq1
      omega
    have hy3 : y % 3 = 2 := by omega
    have ⟨he1, hx_eq⟩ := h2 y x e₁ hy2 hy3 hx2 heq1 hxy
    have he2_ge2 : 2 ≤ e₂ := by
      by_cases h0 : e₂ = 0
      · subst h0; simp at heq2; omega
      · by_cases h1e : e₂ = 1
        · subst h1e; simp at heq2; omega
        · omega
    have h4dvd : 4 ∣ 2 ^ e₂ := by
      have : 2 ^ 2 ∣ 2 ^ e₂ := Nat.pow_dvd_pow 2 he2_ge2
      simpa using this
    rcases h4dvd with ⟨q, hq⟩
    rw [hq] at heq2
    have h4q : 4 * q * z = 4 * (q * z) := by ac_rfl
    omega
  · intro x y z e₁ e₂ hy1 hx2 hy2 hz2 heq1 heq2 hyx hyz
    have hy_ne0 : y % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ y := Nat.dvd_of_mod_eq_zero h0
      rcases hd with ⟨q, hq⟩
      rw [hq] at heq1
      have : 2 ^ e₁ * (3 * q) = 3 * (2 ^ e₁ * q) := by ac_rfl
      omega
    have he1_ge2 : 2 ≤ e₁ := by
      by_cases h0 : e₁ = 0
      · subst h0; simp at heq1; omega
      · by_cases h1e : e₁ = 1
        · subst h1e; simp at heq1; omega
        · omega
    have he2_eq1 : e₂ = 1 := by
      by_cases h0 : e₂ = 0
      · subst h0; simp at heq2; omega
      · by_cases h2e : 2 ≤ e₂
        · have h4 : 4 ≤ 2 ^ e₂ := by
            have : 2 ^ 2 ≤ 2 ^ e₂ := Nat.pow_le_pow_right (by decide) h2e
            simpa using this
          have hmul : 4 * z ≤ 2 ^ e₂ * z := Nat.mul_le_mul_right z h4
          omega
        · omega
    subst he2_eq1
    simp only [Nat.pow_one] at heq2
    -- `3 * y + 1 = 2 * z` with `z` odd implies `3 * y + 1 ≡ 2 (mod 4)`, so `y % 4 = 3`!
    omega

end CollatzResearch
