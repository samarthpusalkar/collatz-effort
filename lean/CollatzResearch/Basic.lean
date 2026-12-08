/-!
# Basic Primitives for Collatz Structural Research

Core definitions and foundational arithmetic lemmas (2-adic and 3-adic valuations,
Lifting the Exponent for `3^k ± 1`, binary Hamming weight `popcount`, and the standard,
shortened, accelerated odd, and unshifted Collatz maps).

All proofs are self-contained in pure Lean 4 with zero external dependencies and zero `sorry`.
-/

namespace CollatzResearch

/-- Generic function iteration `f^[k] x`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iter f k (f x)

@[simp] theorem iter_zero {α : Type} (f : α → α) (x : α) : iter f 0 x = x := rfl

theorem iter_succ {α : Type} (f : α → α) (k : Nat) (x : α) :
    iter f (k + 1) x = iter f k (f x) := rfl

theorem iter_succ_right {α : Type} (f : α → α) (k : Nat) (x : α) :
    iter f (k + 1) x = f (iter f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (f x)

theorem iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iter f (a + b) x = iter f b (iter f a x) := by
  induction a generalizing x with
  | zero => simp [iter]
  | succ a ih =>
    rw [Nat.succ_add, iter_succ, ih (f x), iter_succ]

/-! ## 2-adic valuation `v2` and odd part -/

/-- 2-adic valuation (count of trailing binary zeros), with `v2 0 = 0` by convention. -/
def v2 (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 0 then 1 + v2 (n / 2)
  else 0
termination_by n
decreasing_by omega

@[simp] theorem v2_zero : v2 0 = 0 := by simp [v2]

theorem v2_odd {n : Nat} (h : n % 2 = 1) : v2 n = 0 := by
  unfold v2
  have hne : n ≠ 0 := by omega
  simp [hne, h]

theorem v2_two_mul {n : Nat} (hn : 0 < n) : v2 (2 * n) = v2 n + 1 := by
  conv => lhs; unfold v2
  have hne : 2 * n ≠ 0 := by omega
  have hev : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp [hne, hev, hdiv, Nat.add_comm]

theorem v2_mul_two {n : Nat} (hn : 0 < n) : v2 (n * 2) = v2 n + 1 := by
  rw [Nat.mul_comm]; exact v2_two_mul hn

theorem v2_pow_two_mul (k : Nat) {n : Nat} (hn : 0 < n) : v2 (2 ^ k * n) = k + v2 n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    have hpos : 0 < 2 ^ k * n := Nat.mul_pos (Nat.two_pow_pos k) hn
    rw [h1, v2_two_mul hpos, ih]
    omega

theorem v2_mul_pow_two (k : Nat) {n : Nat} (hn : 0 < n) : v2 (n * 2 ^ k) = v2 n + k := by
  rw [Nat.mul_comm, v2_pow_two_mul k hn, Nat.add_comm]

@[simp] theorem v2_pow_two (k : Nat) : v2 (2 ^ k) = k := by
  have h := v2_pow_two_mul k (n := 1) (by omega)
  simp [v2_odd (n := 1) (by decide)] at h
  exact h

/-- Strip all factors of 2 from `n`. -/
def oddPart (n : Nat) : Nat := n / 2 ^ v2 n

theorem pow_v2_dvd (n : Nat) : 2 ^ v2 n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases hev : n % 2 = 0
      · have hlt : n / 2 < n := by omega
        have hpos : 0 < n / 2 := by omega
        have hn : n = 2 * (n / 2) := by omega
        rw [hn, v2_two_mul hpos]
        have hd : 2 ^ v2 (n / 2) ∣ n / 2 := ih (n / 2) hlt
        rcases hd with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ v2 (n / 2)) 2, Nat.mul_assoc, ← hq]
      · have hodd : n % 2 = 1 := by omega
        rw [v2_odd hodd]
        simp

theorem oddPart_mul_pow_v2 (n : Nat) : oddPart n * 2 ^ v2 n = n :=
  Nat.div_mul_cancel (pow_v2_dvd n)

theorem pow_v2_mul_oddPart (n : Nat) : 2 ^ v2 n * oddPart n = n := by
  rw [Nat.mul_comm]; exact oddPart_mul_pow_v2 n

theorem oddPart_pos {n : Nat} (hn : 0 < n) : 0 < oddPart n := by
  have h := pow_v2_mul_oddPart n
  by_cases h0 : oddPart n = 0
  · rw [h0, Nat.mul_zero] at h; omega
  · omega

theorem oddPart_odd {n : Nat} (hn : 0 < n) : oddPart n % 2 = 1 := by
  by_cases hodd : oddPart n % 2 = 1
  · exact hodd
  · exfalso
    have hev : oddPart n % 2 = 0 := by omega
    have hpos : 0 < oddPart n := oddPart_pos hn
    have hhalf : 0 < oddPart n / 2 := by omega
    have hdecomp : n = 2 ^ (v2 n + 1) * (oddPart n / 2) := by
      have h1 := pow_v2_mul_oddPart n
      have h2 : oddPart n = 2 * (oddPart n / 2) := by omega
      calc n = 2 ^ v2 n * oddPart n := h1.symm
        _ = 2 ^ v2 n * (2 * (oddPart n / 2)) := congrArg (2 ^ v2 n * ·) h2
        _ = (2 ^ v2 n * 2) * (oddPart n / 2) := by rw [Nat.mul_assoc]
        _ = 2 ^ (v2 n + 1) * (oddPart n / 2) := by rw [Nat.pow_succ]
    have hv := v2_pow_two_mul (v2 n + 1) hhalf
    rw [← hdecomp] at hv
    omega

theorem v2_unique {n k m : Nat} (heq : n = 2 ^ k * m) (hodd : m % 2 = 1) :
    v2 n = k ∧ oddPart n = m := by
  have hmpos : 0 < m := by omega
  have hv : v2 n = k := by
    rw [heq, v2_pow_two_mul k hmpos, v2_odd hodd]
    omega
  refine ⟨hv, ?_⟩
  unfold oddPart
  rw [hv, heq, Nat.mul_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]

theorem v2_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) : v2 (a * b) = v2 a + v2 b := by
  have hda := pow_v2_mul_oddPart a
  have hdb := pow_v2_mul_oddPart b
  have hoa := oddPart_odd ha
  have hob := oddPart_odd hb
  have hprod : a * b = 2 ^ (v2 a + v2 b) * (oddPart a * oddPart b) := by
    rw [Nat.pow_add]
    calc a * b = (2 ^ v2 a * oddPart a) * (2 ^ v2 b * oddPart b) := by rw [hda, hdb]
      _ = (2 ^ v2 a * 2 ^ v2 b) * (oddPart a * oddPart b) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (oddPart a), Nat.mul_comm (oddPart a) (2 ^ v2 b),
                Nat.mul_assoc, ← Nat.mul_assoc]
  have hodd : (oddPart a * oddPart b) % 2 = 1 := by
    rw [Nat.mul_mod, hoa, hob]
  exact (v2_unique hprod hodd).1

theorem oddPart_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    oddPart (a * b) = oddPart a * oddPart b := by
  have hda := pow_v2_mul_oddPart a
  have hdb := pow_v2_mul_oddPart b
  have hoa := oddPart_odd ha
  have hob := oddPart_odd hb
  have hprod : a * b = 2 ^ (v2 a + v2 b) * (oddPart a * oddPart b) := by
    rw [Nat.pow_add]
    calc a * b = (2 ^ v2 a * oddPart a) * (2 ^ v2 b * oddPart b) := by rw [hda, hdb]
      _ = (2 ^ v2 a * 2 ^ v2 b) * (oddPart a * oddPart b) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (oddPart a), Nat.mul_comm (oddPart a) (2 ^ v2 b),
                Nat.mul_assoc, ← Nat.mul_assoc]
  have hodd : (oddPart a * oddPart b) % 2 = 1 := by
    rw [Nat.mul_mod, hoa, hob]
  exact (v2_unique hprod hodd).2

/-- Ultrametric inequality for `v2`: if `v2 a < v2 b`, then `v2 (a + b) = v2 a`. -/
theorem v2_add_lt {a b : Nat} (ha : 0 < a) (_hb : 0 < b) (hlt : v2 a < v2 b) :
    v2 (a + b) = v2 a := by
  have hda := pow_v2_mul_oddPart a
  have hdb := pow_v2_mul_oddPart b
  have hoa := oddPart_odd ha
  let d := v2 b - v2 a
  have hd : 1 ≤ d := by omega
  have hvb : v2 b = v2 a + d := by omega
  have hsum : a + b = 2 ^ v2 a * (oddPart a + 2 ^ d * oddPart b) := by
    rw [Nat.mul_add, hda, ← Nat.mul_assoc, ← Nat.pow_add, ← hvb, hdb]
  have h2d : 2 ^ d % 2 = 0 := by
    have : d = (d - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have hodd : (oddPart a + 2 ^ d * oddPart b) % 2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, h2d, hoa]; simp
  exact (v2_unique hsum hodd).1

/-- Ultrametric subtraction: if `v2 b < v2 a`, then `v2 (a - b) = v2 b`. -/
theorem v2_sub_lt {a b : Nat} (hba : b < a) (hb : 0 < b) (hlt : v2 b < v2 a) :
    v2 (a - b) = v2 b := by
  have ha : 0 < a := by omega
  have hda := pow_v2_mul_oddPart a
  have hdb := pow_v2_mul_oddPart b
  have hob := oddPart_odd hb
  let d := v2 a - v2 b
  have hd : 1 ≤ d := by omega
  have hva : v2 a = v2 b + d := by omega
  have ha' : a = 2 ^ v2 b * (2 ^ d * oddPart a) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, ← hva, hda]
  have hle : oddPart b < 2 ^ d * oddPart a := by
    have : 2 ^ v2 b * oddPart b < 2 ^ v2 b * (2 ^ d * oddPart a) := by
      rw [hdb, ← ha']; exact hba
    exact Nat.lt_of_mul_lt_mul_left this
  have hsub : a - b = 2 ^ v2 b * (2 ^ d * oddPart a - oddPart b) := by
    rw [Nat.mul_sub, ← ha', hdb]
  have h2d : 2 ^ d % 2 = 0 := by
    have : d = (d - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have hmul_even : (2 ^ d * oddPart a) % 2 = 0 := by
    rw [Nat.mul_mod, h2d]; simp
  have hodd : (2 ^ d * oddPart a - oddPart b) % 2 = 1 := by omega
  exact (v2_unique hsub hodd).1

/-- Ultrametric subtraction: if `v2 a < v2 b`, then `v2 (a - b) = v2 a`. -/
theorem v2_sub_gt {a b : Nat} (hba : b < a) (hb : 0 < b) (hlt : v2 a < v2 b) :
    v2 (a - b) = v2 a := by
  have ha : 0 < a := by omega
  have hda := pow_v2_mul_oddPart a
  have hdb := pow_v2_mul_oddPart b
  have hoa := oddPart_odd ha
  let d := v2 b - v2 a
  have hd : 1 ≤ d := by omega
  have hvb : v2 b = v2 a + d := by omega
  have hb' : b = 2 ^ v2 a * (2 ^ d * oddPart b) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, ← hvb, hdb]
  have hle : 2 ^ d * oddPart b < oddPart a := by
    have : 2 ^ v2 a * (2 ^ d * oddPart b) < 2 ^ v2 a * oddPart a := by
      rw [← hb', hda]; exact hba
    exact Nat.lt_of_mul_lt_mul_left this
  have hsub : a - b = 2 ^ v2 a * (oddPart a - 2 ^ d * oddPart b) := by
    rw [Nat.mul_sub, hda, ← hb']
  have h2d : 2 ^ d % 2 = 0 := by
    have : d = (d - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have hmul_even : (2 ^ d * oddPart b) % 2 = 0 := by
    rw [Nat.mul_mod, h2d]; simp
  have hodd : (oddPart a - 2 ^ d * oddPart b) % 2 = 1 := by omega
  exact (v2_unique hsub hodd).1

/-- Ultrametric cancellation: if `v2 a = v2 b` and `b < a`, then `v2 (a - b) ≥ v2 a + 1`. -/
theorem v2_sub_eq {a b : Nat} (hba : b < a) (hb : 0 < b) (heq : v2 a = v2 b) :
    v2 a + 1 ≤ v2 (a - b) := by
  have ha : 0 < a := by omega
  have hda := pow_v2_mul_oddPart a
  have hdb := pow_v2_mul_oddPart b
  have hoa := oddPart_odd ha
  have hob := oddPart_odd hb
  have hlt_odd : oddPart b < oddPart a := by
    have : 2 ^ v2 a * oddPart b < 2 ^ v2 a * oddPart a := by
      rw [heq, hdb, ← heq, hda]; exact hba
    exact Nat.lt_of_mul_lt_mul_left this
  have hsub : a - b = 2 ^ v2 a * (oddPart a - oddPart b) := by
    rw [Nat.mul_sub, hda, heq, hdb]
  have hdiff_pos : 0 < oddPart a - oddPart b := by omega
  have hdiff_even : (oddPart a - oddPart b) % 2 = 0 := by omega
  have hhalf_pos : 0 < (oddPart a - oddPart b) / 2 := by omega
  have hsub2 : a - b = 2 ^ (v2 a + 1) * ((oddPart a - oddPart b) / 2) := by
    rw [hsub, Nat.pow_succ, Nat.mul_assoc]
    congr 1; omega
  rw [hsub2, v2_pow_two_mul (v2 a + 1) hhalf_pos]
  omega

/-! ## 3-adic valuation `v3` -/

/-- 3-adic valuation (highest power of 3 dividing `n`), with `v3 0 = 0`. -/
def v3 (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 3 = 0 then 1 + v3 (n / 3)
  else 0
termination_by n
decreasing_by omega

@[simp] theorem v3_zero : v3 0 = 0 := by simp [v3]

theorem v3_not_dvd {n : Nat} (h : n % 3 ≠ 0) : v3 n = 0 := by
  unfold v3
  have hne : n ≠ 0 := by omega
  simp [hne, h]

theorem v3_three_mul {n : Nat} (hn : 0 < n) : v3 (3 * n) = v3 n + 1 := by
  conv => lhs; unfold v3
  have hne : 3 * n ≠ 0 := by omega
  have hd : (3 * n) % 3 = 0 := by omega
  have hdiv : (3 * n) / 3 = n := by omega
  simp [hne, hd, hdiv, Nat.add_comm]

theorem v3_pow_three_mul (k : Nat) {n : Nat} (hn : 0 < n) : v3 (3 ^ k * n) = k + v3 n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 3 ^ (k + 1) * n = 3 * (3 ^ k * n) := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
    have h3pos : 0 < 3 ^ k := Nat.pow_pos (by omega)
    have hpos : 0 < 3 ^ k * n := Nat.mul_pos h3pos hn
    rw [h1, v3_three_mul hpos, ih]
    omega

theorem v3_two_mul (n : Nat) : v3 (2 * n) = v3 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases hd : n % 3 = 0
      · have hlt : n / 3 < n := by omega
        have hpos : 0 < n / 3 := by omega
        have hpos2 : 0 < 2 * (n / 3) := by omega
        have h1 : 2 * n = 3 * (2 * (n / 3)) := by omega
        have h2 : n = 3 * (n / 3) := by omega
        rw [h1, v3_three_mul hpos2, ih (n / 3) hlt]
        conv => rhs; rw [h2, v3_three_mul hpos]
      · have hd2 : (2 * n) % 3 ≠ 0 := by omega
        rw [v3_not_dvd hd2, v3_not_dvd hd]

theorem v3_pow_two_mul (k n : Nat) : v3 (2 ^ k * n) = v3 n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [h1, v3_two_mul, ih]

/-! ## Lifting The Exponent (LTE) Lemma for `3^k ± 1` -/

theorem pow_three_pos (k : Nat) : 0 < 3 ^ k := Nat.pow_pos (by omega)

theorem pow_three_odd (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem pow_three_mod4_even (m : Nat) : 3 ^ (2 * m) % 4 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h, Nat.pow_add, Nat.mul_mod, ih]

theorem pow_three_mod4_odd {k : Nat} (hk : k % 2 = 1) : 3 ^ k % 4 = 3 := by
  have hk' : k = 2 * (k / 2) + 1 := by omega
  rw [hk', Nat.pow_add, Nat.mul_mod, pow_three_mod4_even]

theorem pow_three_mod8_even (m : Nat) : 3 ^ (2 * m) % 8 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h, Nat.pow_add, Nat.mul_mod, ih]

theorem pow_three_mod8_odd {k : Nat} (hk : k % 2 = 1) : 3 ^ k % 8 = 3 := by
  have hk' : k = 2 * (k / 2) + 1 := by omega
  rw [hk', Nat.pow_add, Nat.mul_mod, pow_three_mod8_even]

/-- For odd `k`, `v2 (3^k - 1) = 1`. -/
theorem v2_three_pow_odd_sub_one {k : Nat} (hk : k % 2 = 1) : v2 (3 ^ k - 1) = 1 := by
  have hm := pow_three_mod4_odd hk
  have hge : 3 ≤ 3 ^ k := by
    have hk1 : 1 ≤ k := by omega
    calc 3 = 3 ^ 1 := by simp
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk1
  have hdecomp : 3 ^ k - 1 = 2 ^ 1 * ((3 ^ k - 1) / 2) := by omega
  have hodd : ((3 ^ k - 1) / 2) % 2 = 1 := by omega
  exact (v2_unique hdecomp hodd).1

/-- For odd `k`, `v2 (3^k + 1) = 2`. -/
theorem v2_three_pow_odd_add_one {k : Nat} (hk : k % 2 = 1) : v2 (3 ^ k + 1) = 2 := by
  have hm := pow_three_mod8_odd hk
  have hdecomp : 3 ^ k + 1 = 2 ^ 2 * ((3 ^ k + 1) / 4) := by omega
  have hodd : ((3 ^ k + 1) / 4) % 2 = 1 := by omega
  exact (v2_unique hdecomp hodd).1

/-- Base LTE step: for odd `u`, `v2 (9^u - 1) = 3`. -/
theorem v2_nine_pow_odd_sub_one {u : Nat} (hu : u % 2 = 1) : v2 (3 ^ (2 * u) - 1) = 3 := by
  -- Show 9^u ≡ 9 (mod 16) for odd u, since 9^2 = 81 ≡ 1 (mod 16).
  have hmod16 : ∀ m, 3 ^ (4 * m) % 16 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h : 4 * (m + 1) = 4 * m + 4 := by omega
      rw [h, Nat.pow_add, Nat.mul_mod, ih]
  have hu' : 2 * u = 4 * (u / 2) + 2 := by omega
  have hm16 : 3 ^ (2 * u) % 16 = 9 := by
    rw [hu', Nat.pow_add, Nat.mul_mod, hmod16]
  have hge : 9 ≤ 3 ^ (2 * u) := by
    have : 2 ≤ 2 * u := by omega
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ (2 * u) := Nat.pow_le_pow_right (by omega) this
  have hdecomp : 3 ^ (2 * u) - 1 = 2 ^ 3 * ((3 ^ (2 * u) - 1) / 8) := by omega
  have hodd : ((3 ^ (2 * u) - 1) / 8) % 2 = 1 := by omega
  exact (v2_unique hdecomp hodd).1

/-- Inductive doubling step of LTE: for `m ≥ 1`, `v2 (3^(4m) - 1) = v2 (3^(2m) - 1) + 1`. -/
theorem v2_three_pow_double {m : Nat} (hm : 1 ≤ m) :
    v2 (3 ^ (2 * (2 * m)) - 1) = v2 (3 ^ (2 * m) - 1) + 1 := by
  have hge : 1 ≤ 3 ^ (2 * m) := pow_three_pos (2 * m)
  have hge9 : 9 ≤ 3 ^ (2 * m) := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  have hfac : 3 ^ (2 * (2 * m)) - 1 = (3 ^ (2 * m) - 1) * (3 ^ (2 * m) + 1) := by
    have hexp : 2 * (2 * m) = 2 * m + 2 * m := by omega
    rw [hexp, Nat.pow_add]
    have hx : 1 ≤ 3 ^ (2 * m) := hge
    have hmul : (3 ^ (2 * m) - 1) * 3 ^ (2 * m) + (3 ^ (2 * m) - 1) =
        (3 ^ (2 * m) - 1) * (3 ^ (2 * m) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [← hmul, Nat.sub_mul, Nat.one_mul]
    have hxx : 3 ^ (2 * m) ≤ 3 ^ (2 * m) * 3 ^ (2 * m) := Nat.le_mul_of_pos_right _ hx
    omega
  have hpos1 : 0 < 3 ^ (2 * m) - 1 := by omega
  have hpos2 : 0 < 3 ^ (2 * m) + 1 := by omega
  have hv_plus : v2 (3 ^ (2 * m) + 1) = 1 := by
    have hm4 := pow_three_mod4_even m
    have hdecomp : 3 ^ (2 * m) + 1 = 2 ^ 1 * ((3 ^ (2 * m) + 1) / 2) := by omega
    have hodd : ((3 ^ (2 * m) + 1) / 2) % 2 = 1 := by omega
    exact (v2_unique hdecomp hodd).1
  rw [hfac, v2_mul hpos1 hpos2, hv_plus]

/-- Full LTE Lemma for even exponents: `v2 (3^(2m) - 1) = v2 m + 3` for all `m ≥ 1`. -/
theorem v2_three_pow_even_sub_one {m : Nat} (hm : 1 ≤ m) :
    v2 (3 ^ (2 * m) - 1) = v2 m + 3 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · rw [v2_odd hodd, v2_nine_pow_odd_sub_one hodd]
    · have hm2 : 1 ≤ m / 2 := by omega
      have hlt : m / 2 < m := by omega
      have hmeq : m = 2 * (m / 2) := by omega
      conv => lhs; rw [hmeq]
      rw [v2_three_pow_double hm2, ih (m / 2) hlt hm2]
      conv => rhs; rw [hmeq, v2_two_mul hm2]

/-- Equivalent LTE form: for even `k ≥ 2`, `v2 (3^k - 1) = v2 k + 2`. -/
theorem v2_three_pow_even_k {k : Nat} (hk : 2 ≤ k) (hev : k % 2 = 0) :
    v2 (3 ^ k - 1) = v2 k + 2 := by
  have hm : 1 ≤ k / 2 := by omega
  have hkeq : k = 2 * (k / 2) := by omega
  conv => lhs; rw [hkeq]
  rw [v2_three_pow_even_sub_one hm]
  conv => rhs; rw [hkeq, v2_two_mul hm]

/-! ## Rightmost-ones run `rk` and binary Hamming weight `popcount` -/

/-- Length of the rightmost contiguous block of `1`-bits in binary: `rk(n) = v2(n + 1)`. -/
def rk (n : Nat) : Nat := v2 (n + 1)

/-- Binary Hamming weight (number of `1`-bits in binary representation). -/
def popcount (n : Nat) : Nat :=
  if h : n = 0 then 0
  else (n % 2) + popcount (n / 2)
termination_by n
decreasing_by omega

@[simp] theorem popcount_zero : popcount 0 = 0 := by simp [popcount]
@[simp] theorem popcount_one : popcount 1 = 1 := by unfold popcount; simp

theorem popcount_two_mul (n : Nat) : popcount (2 * n) = popcount n := by
  by_cases h0 : n = 0
  · subst h0; simp
  · conv => lhs; unfold popcount
    have hne : 2 * n ≠ 0 := by omega
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : (2 * n) / 2 = n := by omega
    simp [hne, hmod, hdiv]

theorem popcount_two_mul_add_one (n : Nat) : popcount (2 * n + 1) = popcount n + 1 := by
  conv => lhs; unfold popcount
  have hne : 2 * n + 1 ≠ 0 := by omega
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [dite_eq_right (fun h => absurd h hne), hmod, hdiv, Nat.add_comm]

theorem popcount_mul_pow_two (n k : Nat) : popcount (n * 2 ^ k) = popcount n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : n * 2 ^ (k + 1) = 2 * (n * 2 ^ k) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (n * 2 ^ k) 2]
    rw [h, popcount_two_mul, ih]

theorem popcount_pow_two_mul (k n : Nat) : popcount (2 ^ k * n) = popcount n := by
  rw [Nat.mul_comm]; exact popcount_mul_pow_two n k

@[simp] theorem popcount_pow_two (k : Nat) : popcount (2 ^ k) = 1 := by
  have h := popcount_mul_pow_two 1 k
  simp at h
  exact h

theorem popcount_repunit (k : Nat) : popcount (2 ^ k - 1) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos := Nat.two_pow_pos k
    have h : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [Nat.pow_succ]; omega
    rw [h, popcount_two_mul_add_one, ih]

/-- Carry-free additivity of `popcount` for disjoint bit supports (`a < 2^k`). -/
theorem popcount_disjoint_add (k b a : Nat) (ha : a < 2 ^ k) :
    popcount (b * 2 ^ k + a) = popcount b + popcount a := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0; simp
  | succ k ih =>
    have hdiv_lt : a / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at ha; omega
    by_cases hev : a % 2 = 0
    · have h1 : b * 2 ^ (k + 1) + a = 2 * (b * 2 ^ k + a / 2) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (b * 2 ^ k) 2]
        omega
      have h2 : a = 2 * (a / 2) := by omega
      rw [h1, popcount_two_mul, ih (a / 2) hdiv_lt]
      conv => rhs; rw [h2, popcount_two_mul]
    · have h1 : b * 2 ^ (k + 1) + a = 2 * (b * 2 ^ k + a / 2) + 1 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (b * 2 ^ k) 2]
        omega
      have h2 : a = 2 * (a / 2) + 1 := by omega
      rw [h1, popcount_two_mul_add_one, ih (a / 2) hdiv_lt]
      conv => rhs; rw [h2, popcount_two_mul_add_one]
      omega

theorem popcount_odd_sub_one {n : Nat} (hodd : n % 2 = 1) :
    popcount (n - 1) + 1 = popcount n := by
  have h1 : n = 2 * (n / 2) + 1 := by omega
  have h2 : n - 1 = 2 * (n / 2) := by omega
  rw [h2, popcount_two_mul]
  conv => rhs; rw [h1, popcount_two_mul_add_one]

/-! ## The Collatz Maps -/

/-- Standard Collatz step: `n / 2` if even, `3n + 1` if odd. -/
def collatzStd (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Shortened (Terras) Collatz step `T`: `n / 2` if even, `(3n + 1) / 2` if odd. -/
def collatzShort (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Accelerated odd-to-odd (Syracuse) Collatz step `C(x) = (3x + 1) / 2^{v2(3x + 1)}`. -/
def collatzOdd (x : Nat) : Nat :=
  oddPart (3 * x + 1)

/-- Lowest set bit `LSB(u) = 2^{v2(u)}` for `u > 0`, and `0` for `u = 0`. -/
def lsb (u : Nat) : Nat :=
  if u = 0 then 0 else 2 ^ v2 u

/-- Unshifted Collatz recurrence step `U_{n+1} = 3 U_n + LSB(U_n)`. -/
def unshiftedStep (u : Nat) : Nat :=
  3 * u + lsb u

theorem collatzShort_odd {n : Nat} (h : n % 2 = 1) :
    collatzShort n = (3 * n + 1) / 2 := by
  unfold collatzShort
  have hne : n % 2 ≠ 0 := by omega
  simp [hne]

theorem collatzShort_even {n : Nat} (h : n % 2 = 0) :
    collatzShort n = n / 2 := by
  unfold collatzShort
  simp [h]

theorem collatzStd_two_steps_of_odd {n : Nat} (h : n % 2 = 1) :
    collatzStd (collatzStd n) = collatzShort n := by
  unfold collatzStd collatzShort
  have hne : n % 2 ≠ 0 := by omega
  have hev : (3 * n + 1) % 2 = 0 := by omega
  simp [hne, hev]

theorem collatzOdd_odd {x : Nat} : collatzOdd x % 2 = 1 :=
  oddPart_odd (by omega)

theorem collatzOdd_pos {x : Nat} : 0 < collatzOdd x :=
  oddPart_pos (by omega)

theorem pow_v2_mul_collatzOdd (x : Nat) :
    2 ^ v2 (3 * x + 1) * collatzOdd x = 3 * x + 1 :=
  pow_v2_mul_oddPart (3 * x + 1)

end CollatzResearch
