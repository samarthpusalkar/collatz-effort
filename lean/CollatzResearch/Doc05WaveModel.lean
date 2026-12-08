import CollatzResearch.Basic
import CollatzResearch.Doc01Lattice
import CollatzResearch.Doc03StructuralDynamics

/-!
# Monograph 5: Base-Agnostic Algebra, Binomial Waves, 2-Adic Diophantine Encoding & Density Laws

Formal Lean 4 proofs of Theorems 5.1 through 5.4 and the binomial expansion `3^S = (2 + 1)^S`
from `docs/05-base-agnostic-wave-model.md`.
-/

namespace CollatzResearch

/-! ## Section 2: Binomial Expansion `(2 + 1)^S = 3^S` -/

/-- Pascal's binomial coefficient `choose n k`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Weighted sum `∑_{j=0}^{m} binom s j * 2^j`. -/
def binomPow2Sum (s : Nat) : Nat → Nat
  | 0 => binom s 0 * 2 ^ 0
  | m + 1 => binomPow2Sum s m + binom s (m + 1) * 2 ^ (m + 1)

theorem binom_gt_zero {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h1 : binom n k = 0 := ih (k := k) (by omega)
      have h2 : binom n (k + 1) = 0 := ih (k := k + 1) (by omega)
      simp only [binom, h1, h2]

theorem binomPow2Sum_succ_step (s m : Nat) :
    binomPow2Sum (s + 1) (m + 1) =
    binomPow2Sum s (m + 1) + 2 * binomPow2Sum s m := by
  induction m with
  | zero =>
    simp [binomPow2Sum, binom]
    omega
  | succ m ih =>
    unfold binomPow2Sum
    rw [ih]
    have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    simp only [binom]
    rw [Nat.add_mul, hpow]
    have hmul : binom s (m + 1) * (2 * 2 ^ (m + 1)) = 2 * (binom s (m + 1) * 2 ^ (m + 1)) := by
      rw [Nat.mul_left_comm]
    rw [hmul, Nat.mul_add]
    omega

/-- **Binomial Wave Identity:** `∑_{j=0}^{S} binom(S, j) * 2^j = 3^S`. -/
theorem binomial_wave_three_pow (s : Nat) : binomPow2Sum s s = 3 ^ s := by
  induction s with
  | zero => simp [binomPow2Sum, binom]
  | succ s ih =>
    rw [binomPow2Sum_succ_step]
    have htop : binomPow2Sum s (s + 1) = binomPow2Sum s s := by
      change binomPow2Sum s s + binom s (s + 1) * 2 ^ (s + 1) = binomPow2Sum s s
      rw [binom_gt_zero (by omega)]
      simp
    rw [htop, ih, Nat.pow_succ]
    omega

/-! ## Section 3: Exact Repunit Decay & Implicit 2-Adic Diophantine Encoding -/

/-- **Theorem 5.1 (Exact Decay of `2^k - 1` and Initial 2-Adic Valuation):**
1. In exactly `2k` standard Collatz steps, `2^k - 1` reaches `3^k - 1`.
2. `v2(3^k - 1) = 1` for odd `k`, and `v2(k) + 2` for even `k ≥ 2`. -/
theorem theorem_5_1_repunit_decay (k : Nat) :
    iter collatzStd (2 * k) (2 ^ k - 1) = 3 ^ k - 1 := by
  have hlat : latticeVal k 0 = 2 ^ k - 1 := by simp [latticeVal]
  have hcol : latticeCollapse k 0 = 3 ^ k - 1 := by simp [latticeCollapse]
  rw [← hlat, ← hcol]
  exact theorem_1_3_collapse_std k 0

theorem theorem_5_1_initial_valuation {k : Nat} (hk : 1 ≤ k) :
    v2 (3 ^ k - 1) = if k % 2 = 1 then 1 else v2 k + 2 := by
  split
  · rename_i hodd
    exact v2_three_pow_odd_sub_one hodd
  · rename_i hev
    have hk2 : 2 ≤ k := by omega
    exact v2_three_pow_even_k hk2 (by omega)

/-- State record for the implicit 2-adic Diophantine trajectory after `E_0(k) = 3^k - 1`
(Theorem 5.2): `(oddState O_m, cumulativeDivisions C_m, carrySum S_m)`. -/
def diophState (k : Nat) : Nat → Nat × Nat × Nat
  | 0 =>
    let tau1 := v2 (3 ^ k - 1)
    (oddPart (3 ^ k - 1), tau1, 0)
  | n + 1 =>
    let (om, cm, sm) := diophState k n
    let tauNext := v2 (3 * om + 1)
    (collatzOdd om, cm + tauNext, 3 * sm + 2 ^ cm)

/-- **Theorem 5.2 (Implicit 2-Adic Diophantine Trajectory Encoding):**
At post-decay index `n` (representing `m = n + 1` in `docs/05`):
1. `O_{n+1} = C^(k + n)(2^k - 1)`.
2. Exact Diophantine equation: `2^{C_{n+1}} * O_{n+1} = 3^{k + n} - 3^n + S_{n+1}`.
3. Reaching `1` at `n` is equivalent to `2^{C_{n+1}} = 3^{k + n} - 3^n + S_{n+1}`. -/
theorem theorem_5_2_diophantine_encoding {k : Nat} (hk : 1 ≤ k) (n : Nat) :
    let (om, cm, sm) := diophState k n
    om = iter collatzOdd (k + n) (2 ^ k - 1) ∧
    2 ^ cm * om = 3 ^ (k + n) - 3 ^ n + sm := by
  induction n with
  | zero =>
    simp only [diophState, Nat.add_zero, Nat.pow_zero]
    refine ⟨(repunit_decay_step_k hk).symm, ?_⟩
    exact pow_v2_mul_oddPart (3 ^ k - 1)
  | succ n ih =>
    rcases ih with ⟨hom, heq⟩
    simp only [diophState]
    have h1 : collatzOdd (diophState k n).1 = iter collatzOdd (k + (n + 1)) (2 ^ k - 1) := by
      have : k + (n + 1) = (k + n) + 1 := by omega
      rw [this, iter_succ_right, ← hom]
    refine ⟨h1, ?_⟩
    let om := (diophState k n).1
    let cm := (diophState k n).2.1
    let sm := (diophState k n).2.2
    show 2 ^ (cm + v2 (3 * om + 1)) * collatzOdd om = 3 ^ (k + (n + 1)) - 3 ^ (n + 1) + (3 * sm + 2 ^ cm)
    have hstep := pow_v2_mul_collatzOdd om
    have hmul : 2 ^ (cm + v2 (3 * om + 1)) * collatzOdd om =
        2 ^ cm * (3 * om + 1) := by
      rw [Nat.pow_add, Nat.mul_assoc, hstep]
    rw [hmul, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ cm) 3,
        Nat.mul_assoc, heq, Nat.mul_add]
    have hle : 3 ^ n ≤ 3 ^ (k + n) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3a : 3 * 3 ^ (k + n) = 3 ^ (k + (n + 1)) := by
      have : k + (n + 1) = (k + n) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have h3b : 3 * 3 ^ n = 3 ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [Nat.mul_sub, h3a, h3b, Nat.add_assoc]

/-! ## Section 4: Window Periodicity & Exact Mod-8 Invariant -/

/-- **Theorem 5.3(1) (Exact Modular Reduction):**
When `1 ≤ l ≤ k`, `(3^t * (2^k - 1)) % 2^l = 2^l - 3^t % 2^l`. -/
theorem theorem_5_3_modular_reduction {k l : Nat} (hl : 1 ≤ l) (hlk : l ≤ k) (t : Nat) :
    (3 ^ t * (2 ^ k - 1)) % 2 ^ l = 2 ^ l - 3 ^ t % 2 ^ l := by
  have hmod_pos : 0 < 3 ^ t % 2 ^ l := by
    by_cases h0 : 3 ^ t % 2 ^ l = 0
    · exfalso
      have h2dvd : 2 ∣ 2 ^ l := by
        have : l = (l - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      have hdvd : 2 ^ l ∣ 3 ^ t := Nat.dvd_of_mod_eq_zero h0
      have h23 : 2 ∣ 3 ^ t := Nat.dvd_trans h2dvd hdvd
      have hodd := pow_three_odd t
      omega
    · omega
  have hmod_lt : 3 ^ t % 2 ^ l < 2 ^ l := Nat.mod_lt _ (Nat.two_pow_pos l)
  have hpow : 2 ^ k = 2 ^ l * 2 ^ (k - l) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos3 := pow_three_pos t
  have hpos2k := Nat.two_pow_pos k
  have hdiv := Nat.div_add_mod (3 ^ t) (2 ^ l)
  have hlt_q : 3 ^ t / 2 ^ l < 3 ^ t * 2 ^ (k - l) := by
    have h1 : 3 ^ t / 2 ^ l < 3 ^ t := by
      have h2ge : 2 ≤ 2 ^ l := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) hl
      exact Nat.div_lt_self hpos3 h2ge
    have h2 : 3 ^ t ≤ 3 ^ t * 2 ^ (k - l) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  have hdecomp : 3 ^ t * (2 ^ k - 1) =
      (3 ^ t * 2 ^ (k - l) - 3 ^ t / 2 ^ l - 1) * 2 ^ l + (2 ^ l - 3 ^ t % 2 ^ l) := by
    rw [Nat.mul_sub, Nat.mul_one, hpow, Nat.mul_left_comm, Nat.mul_comm (2 ^ l)]
    rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul]
    have ha : 3 ^ t * 2 ^ (k - l) * 2 ^ l ≥ 3 ^ t / 2 ^ l * 2 ^ l + 2 ^ l := by
      have h1 : 3 ^ t / 2 ^ l + 1 ≤ 3 ^ t * 2 ^ (k - l) := by omega
      have h2 := Nat.mul_le_mul_right (2 ^ l) h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      exact h2
    have hdm : 3 ^ t / 2 ^ l * 2 ^ l + 3 ^ t % 2 ^ l = 3 ^ t := by
      rw [Nat.mul_comm]; exact hdiv
    omega
  rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- **Theorem 5.3(2) (Exact Order `2^(l - 2)` of `3` Modulo `2^l` via LTE):**
For every `l ≥ 3`:
1. `3^(2^(l - 2)) ≡ 1 (mod 2^l)`,
2. `3^(2^(l - 3)) ≢ 1 (mod 2^l)` (exact minimal 2-power period!),
3. For any `k ≥ l`, `(3^(2^(l - 2)) * (2^k - 1)) % 2^l = 2^l - 1` (100% density return). -/
theorem theorem_5_3_exact_order {l : Nat} (hl : 3 ≤ l) :
    3 ^ (2 ^ (l - 2)) % 2 ^ l = 1 ∧
    3 ^ (2 ^ (l - 3)) % 2 ^ l ≠ 1 := by
  have hev_full : 2 ^ (l - 2) = 2 * 2 ^ (l - 3) := by
    have : l - 2 = (l - 3) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have hv_full : v2 (3 ^ (2 ^ (l - 2)) - 1) = l := by
    rw [hev_full, v2_three_pow_even_sub_one (Nat.two_pow_pos (l - 3)), v2_pow_two]
    omega
  have hdvd_full : 2 ^ l ∣ 3 ^ (2 ^ (l - 2)) - 1 := by
    have hbase := pow_v2_dvd (3 ^ (2 ^ (l - 2)) - 1)
    rw [hv_full] at hbase
    exact hbase
  have h1 : 3 ^ (2 ^ (l - 2)) % 2 ^ l = 1 := by
    rcases hdvd_full with ⟨q, hq⟩
    have hpos3 := pow_three_pos (2 ^ (l - 2))
    have h2ge : 2 ≤ 2 ^ l := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) (by omega)
    have hmod : 3 ^ (2 ^ (l - 2)) = 2 ^ l * q + 1 := by omega
    rw [hmod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h1, ?_⟩
  intro hcontra
  have hpos3 := pow_three_pos (2 ^ (l - 3))
  have hdvd_half : 2 ^ l ∣ 3 ^ (2 ^ (l - 3)) - 1 := by
    apply Nat.dvd_of_mod_eq_zero
    have h2ge : 2 ≤ 2 ^ l := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) (by omega)
    have hdm := Nat.div_add_mod (3 ^ (2 ^ (l - 3))) (2 ^ l)
    rw [hcontra] at hdm
    have hsub : 3 ^ (2 ^ (l - 3)) - 1 = 2 ^ l * (3 ^ (2 ^ (l - 3)) / 2 ^ l) := by omega
    rw [hsub, Nat.mul_mod_right]
  have hv_half : v2 (3 ^ (2 ^ (l - 3)) - 1) < l := by
    by_cases hl3 : l = 3
    · subst hl3
      have h31 : (3 : Nat) ^ (2 ^ (3 - 3)) - 1 = 2 := by decide
      rw [h31]
      have hv2 : v2 2 = 1 := (v2_unique (n := 2) (k := 1) (m := 1) (by decide) (by decide)).1
      omega
    · have hl4 : 4 ≤ l := by omega
      have hev : 2 ^ (l - 3) = 2 * 2 ^ (l - 4) := by
        have : l - 3 = (l - 4) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [hev, v2_three_pow_even_sub_one (Nat.two_pow_pos (l - 4)), v2_pow_two]
      omega
  have hsub_pos : 0 < 3 ^ (2 ^ (l - 3)) - 1 := by
    have hge3 : 3 ≤ 3 ^ (2 ^ (l - 3)) := by
      calc 3 = 3 ^ 1 := by simp
        _ ≤ 3 ^ (2 ^ (l - 3)) := Nat.pow_le_pow_right (by omega) (Nat.two_pow_pos _)
    omega
  rcases hdvd_half with ⟨q, hq⟩
  have hqpos : 0 < q := by
    by_cases h0 : q = 0
    · rw [h0, Nat.mul_zero] at hq; omega
    · omega
  have hv_ge : l ≤ v2 (3 ^ (2 ^ (l - 3)) - 1) := by
    rw [hq, v2_pow_two_mul l hqpos]; omega
  omega

theorem theorem_5_3_window_return {k l : Nat} (hl : 3 ≤ l) (hlk : l ≤ k) :
    (3 ^ (2 ^ (l - 2)) * (2 ^ k - 1)) % 2 ^ l = 2 ^ l - 1 := by
  rw [theorem_5_3_modular_reduction (by omega) hlk, (theorem_5_3_exact_order hl).1]

/-- **Theorem 5.3(3) (Exact Mod-8 Invariant Fixing Bits 0 and 2):**
For `k ≥ 3` and every `t ≥ 0`:
`(3^t * (2^k - 1)) % 8 = 7` if `t` is even, and `5` if `t` is odd.
Hence bit `0` and bit `2` are identically `1` for every `t`. -/
theorem theorem_5_3_mod8_invariant {k : Nat} (hk : 3 ≤ k) (t : Nat) :
    (3 ^ t * (2 ^ k - 1)) % 8 = if t % 2 = 0 then 7 else 5 := by
  have hred := theorem_5_3_modular_reduction (k := k) (l := 3) (by omega) hk t
  have h23 : (2 : Nat) ^ 3 = 8 := by decide
  rw [h23] at hred
  rw [hred]
  split
  · rename_i hev
    have ht : t = 2 * (t / 2) := by omega
    rw [ht, pow_three_mod8_even]
  · rename_i hodd
    rw [pow_three_mod8_odd (by omega)]

/-! ## Section 5: Linear Carry Superposition & Continuous `rk` Carry Annihilation -/

/-- Geometric carry wave sum `∑_{i=0}^{s-1} 3^{s - 1 - i} * 2^i`. -/
def carryWaveSum : Nat → Nat
  | 0 => 0
  | s + 1 => 3 * carryWaveSum s + 2 ^ s

/-- **Theorem 5.4(3a) (Geometric Carry Wave Closed Form):**
`carryWaveSum s = 3^s - 2^s` for every `s ≥ 0`. -/
theorem theorem_5_4_carry_wave_sum (s : Nat) :
    carryWaveSum s = 3 ^ s - 2 ^ s := by
  induction s with
  | zero => simp [carryWaveSum]
  | succ s ih =>
    unfold carryWaveSum
    rw [ih]
    have hle : 2 ^ s ≤ 3 ^ s := Nat.pow_le_pow_left (by omega) s
    have h3 : 3 * 3 ^ s = 3 ^ (s + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ]; omega
    rw [Nat.mul_sub, h3, h2]
    have h3le : 3 * 2 ^ s ≤ 3 ^ (s + 1) := by
      have : 3 * 2 ^ s ≤ 3 * 3 ^ s := Nat.mul_le_mul_left 3 hle
      omega
    omega

/-- **Theorem 5.4(3b) (Continuous `rk` Carry Annihilation):**
During countdown (`s ≤ k`), adding the continuous geometric carry wave to the pure isolated
expansion `3^s * (2^k - 1)` cancels the `-3^s` tail identically:
`3^s * (2^k - 1) + carryWaveSum s = 3^s * 2^k - 2^s`. -/
theorem theorem_5_4_rk_carry_annihilation {k s : Nat} (_hs : s ≤ k) :
    3 ^ s * (2 ^ k - 1) + carryWaveSum s = 3 ^ s * 2 ^ k - 2 ^ s := by
  rw [theorem_5_4_carry_wave_sum, Nat.mul_sub, Nat.mul_one]
  have h1 : 2 ^ s ≤ 3 ^ s := Nat.pow_le_pow_left (by omega) s
  have h2 : 3 ^ s ≤ 3 ^ s * 2 ^ k := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
  omega

/-- **Theorem 5.4(2) (Periodic Carry Superposition Closed Form):**
For carry magnitude `2^p` injected every `P ≥ 1` steps, the geometric sum `∑_{m=1}^{N} 3^{(N-m)P}`
satisfies `(3^P - 1) * periodicGeom P N = 3^(N * P) - 1`. -/
def periodicGeom (P : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 3 ^ P * periodicGeom P n + 1

theorem theorem_5_4_periodic_carry_superposition (P N : Nat) :
    (3 ^ P - 1) * periodicGeom P N = 3 ^ (N * P) - 1 := by
  induction N with
  | zero => simp [periodicGeom]
  | succ N ih =>
    unfold periodicGeom
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, ih]
    have hpos3P := pow_three_pos P
    have hpos3NP := pow_three_pos (N * P)
    have hmul : 3 ^ P * 3 ^ (N * P) = 3 ^ ((N + 1) * P) := by
      rw [← Nat.pow_add]
      congr 1
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [Nat.mul_sub, Nat.mul_one, hmul]
    have hle : 3 ^ P ≤ 3 ^ ((N + 1) * P) := by
      apply Nat.pow_le_pow_right (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega

end CollatzResearch
