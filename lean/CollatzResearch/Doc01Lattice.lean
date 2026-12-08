import CollatzResearch.Basic

/-!
# Monograph 1: The Lattice Perspective & Grid Representations

Formal Lean 4 proofs of Theorems 1.1, 1.2, 1.3, Corollary 1.4, and the bijective
2-adic odd-part matrix from `docs/01-lattice-perspective.md`.
-/

namespace CollatzResearch

/-- The 2020 fourth-quadrant lattice valuation `g(x, -y) = 2^x (y + 1) - 1`. -/
def latticeVal (x y : Nat) : Nat :=
  2 ^ x * (y + 1) - 1

/-- Lattice step coordinate map `f(x, -y) = (x - 1, -(3y + 2))`. -/
def latticeCoordStep (p : Nat × Nat) : Nat × Nat :=
  (p.1 - 1, 3 * p.2 + 2)

/-- Iterated lattice collapse value `H(x, -y) = 3^x (y + 1) - 1`. -/
def latticeCollapse (x y : Nat) : Nat :=
  3 ^ x * (y + 1) - 1

/-- Companion 2-adic odd-part matrix `M(r, c) = (2r + 1) * 2^c`. -/
def oddMatrix (r c : Nat) : Nat :=
  (2 * r + 1) * 2 ^ c

theorem latticeVal_add_one (x y : Nat) : latticeVal x y + 1 = 2 ^ x * (y + 1) := by
  unfold latticeVal
  have h1 : 1 ≤ 2 ^ x * (y + 1) := Nat.mul_pos (Nat.two_pow_pos x) (by omega)
  omega

/-- **Theorem 1.1 (Lattice Coverage & Uniqueness):**
For any `t ≥ 0` and any `0 ≤ x ≤ v2(t + 1)`, `y = (t + 1) / 2^x - 1` is the unique
row index satisfying `g(x, -y) = t`. -/
theorem theorem_1_1_lattice_coverage (t x : Nat) (hx : x ≤ v2 (t + 1)) :
    let y := (t + 1) / 2 ^ x - 1
    latticeVal x y = t ∧ ∀ y', latticeVal x y' = t → y' = y := by
  have hdvd : 2 ^ x ∣ t + 1 := by
    have h1 : 2 ^ x ∣ 2 ^ v2 (t + 1) := Nat.pow_dvd_pow 2 hx
    exact Nat.dvd_trans h1 (pow_v2_dvd (t + 1))
  have hmul : 2 ^ x * ((t + 1) / 2 ^ x) = t + 1 := Nat.mul_div_cancel' hdvd
  have hqpos : 1 ≤ (t + 1) / 2 ^ x := by
    by_cases h0 : (t + 1) / 2 ^ x = 0
    · rw [h0, Nat.mul_zero] at hmul; omega
    · exact Nat.pos_of_ne_zero h0
  refine ⟨?_, ?_⟩
  · unfold latticeVal
    have hadd : (t + 1) / 2 ^ x - 1 + 1 = (t + 1) / 2 ^ x := by omega
    rw [hadd, hmul]; omega
  · intro y' hy'
    have h1 := latticeVal_add_one x y'
    rw [hy'] at h1
    have h2 : 2 ^ x * (y' + 1) = 2 ^ x * ((t + 1) / 2 ^ x) := by rw [← h1, hmul]
    have h3 : y' + 1 = (t + 1) / 2 ^ x := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos x) h2
    omega

/-- **Theorem 1.1(2):** Column `x = 0` contains all non-negative integers (`g(0, -y) = y`). -/
theorem theorem_1_1_col0 (y : Nat) : latticeVal 0 y = y := by
  unfold latticeVal; simp

/-- **Theorem 1.1(3):** Every entry in columns `x ≥ 1` is strictly odd. -/
theorem theorem_1_1_odd_cols {x : Nat} (hx : 1 ≤ x) (y : Nat) :
    latticeVal x y % 2 = 1 := by
  have h1 := latticeVal_add_one x y
  have h2x : 2 ^ x % 2 = 0 := by
    have hx' : x = (x - 1) + 1 := by omega
    rw [hx', Nat.pow_succ]; omega
  have hev : (latticeVal x y + 1) % 2 = 0 := by
    rw [h1, Nat.mul_mod, h2x]; simp
  omega

/-- **Theorem 1.1(4):** At the canonical (rightmost) coordinate `x = v2(t + 1)`,
the canonical row index `y = (t + 1) / 2^x - 1` is strictly even. -/
theorem theorem_1_1_canonical_even (t : Nat) :
    ((t + 1) / 2 ^ v2 (t + 1) - 1) % 2 = 0 := by
  have hodd : oddPart (t + 1) % 2 = 1 := oddPart_odd (by omega)
  unfold oddPart at hodd
  omega

/-- **Theorem 1.2 (Lattice Step Law):**
For `x ≥ 1`, `T(g(x, -y)) = g(x - 1, -(3y + 2))`. -/
theorem theorem_1_2_lattice_step {x : Nat} (hx : 1 ≤ x) (y : Nat) :
    collatzShort (latticeVal x y) = latticeVal (x - 1) (3 * y + 2) := by
  rw [collatzShort_odd (theorem_1_1_odd_cols hx y)]
  have hpos : 1 ≤ 2 ^ (x - 1) * (y + 1) := Nat.mul_pos (Nat.two_pow_pos (x - 1)) (by omega)
  have hx' : 2 ^ x = 2 * 2 ^ (x - 1) := by
    have h : x = (x - 1) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
  unfold latticeVal
  rw [hx', Nat.mul_assoc]
  have hsub : 3 * (2 * (2 ^ (x - 1) * (y + 1)) - 1) + 1 =
      2 * (2 ^ (x - 1) * (3 * y + 2 + 1) - 1) := by
    have hmul : 2 ^ (x - 1) * (3 * y + 2 + 1) = 3 * (2 ^ (x - 1) * (y + 1)) := by
      have : 3 * y + 2 + 1 = 3 * (y + 1) := by omega
      rw [this, Nat.mul_left_comm]
    rw [hmul]; omega
  rw [hsub]
  omega

/-- **Theorem 1.3(1) (Iterated Lattice Step Formula):**
After `s ≤ x` shortened steps, `T^[s](g(x, -y)) = g(x - s, -(3^s(y + 1) - 1)) = 3^s * 2^(x - s)(y + 1) - 1`. -/
theorem theorem_1_3_iterated_step (x y s : Nat) (hs : s ≤ x) :
    iter collatzShort s (latticeVal x y) = latticeVal (x - s) (3 ^ s * (y + 1) - 1) ∧
    latticeVal (x - s) (3 ^ s * (y + 1) - 1) = 3 ^ s * 2 ^ (x - s) * (y + 1) - 1 := by
  have h2 : ∀ a b c : Nat,
      latticeVal a (3 ^ b * (c + 1) - 1) = 3 ^ b * 2 ^ a * (c + 1) - 1 := by
    intro a b c
    unfold latticeVal
    have hpos : 1 ≤ 3 ^ b * (c + 1) := Nat.mul_pos (pow_three_pos b) (by omega)
    have hadd : 3 ^ b * (c + 1) - 1 + 1 = 3 ^ b * (c + 1) := by omega
    rw [hadd]
    have hcomm : 2 ^ a * (3 ^ b * (c + 1)) = 3 ^ b * 2 ^ a * (c + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ a) (3 ^ b)]
    rw [hcomm]
  refine ⟨?_, h2 (x - s) s y⟩
  induction s with
  | zero => simp [iter]
  | succ s ih =>
    have hs' : s ≤ x := by omega
    have hge1 : 1 ≤ x - s := by omega
    rw [iter_succ_right, ih hs', theorem_1_2_lattice_step hge1]
    have hpos : 1 ≤ 3 ^ s * (y + 1) := Nat.mul_pos (pow_three_pos s) (by omega)
    have hxsub : x - s - 1 = x - (s + 1) := by omega
    have hy : 3 * (3 ^ s * (y + 1) - 1) + 2 = 3 ^ (s + 1) * (y + 1) - 1 := by
      have hp : 3 ^ (s + 1) * (y + 1) = 3 * (3 ^ s * (y + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ s) 3, Nat.mul_assoc]
      rw [hp]; omega
    rw [hxsub, hy]

/-- **Theorem 1.3(2) (Iterated Lattice Collapse — Shortened & Standard Forms):**
In `x` shortened steps (equivalently `2x` standard Collatz steps), `g(x, -y)` collapses
to `H(x, -y) = 3^x(y + 1) - 1`. -/
theorem theorem_1_3_collapse_short (x y : Nat) :
    iter collatzShort x (latticeVal x y) = latticeCollapse x y := by
  have h := theorem_1_3_iterated_step x y x (Nat.le_refl x)
  rw [h.1, h.2]
  simp [latticeCollapse]

theorem theorem_1_3_collapse_std (x y : Nat) :
    iter collatzStd (2 * x) (latticeVal x y) = latticeCollapse x y := by
  have hstep : ∀ s, s ≤ x →
      iter collatzStd (2 * s) (latticeVal x y) = iter collatzShort s (latticeVal x y) := by
    intro s hs
    induction s with
    | zero => simp [iter]
    | succ s ih =>
      have hs' : s ≤ x := by omega
      have h2s : 2 * (s + 1) = 2 * s + 2 := by omega
      rw [h2s, iter_add, ih hs']
      conv => rhs; rw [iter_succ_right]
      have hmid := (theorem_1_3_iterated_step x y s hs').1
      have hodd : iter collatzShort s (latticeVal x y) % 2 = 1 := by
        rw [hmid]
        exact theorem_1_1_odd_cols (by omega) _
      simpa [iter] using collatzStd_two_steps_of_odd hodd
  rw [hstep x (Nat.le_refl x), theorem_1_3_collapse_short]

/-- **Theorem 1.3(3) (Parity Law):**
`H(x, -y) ≡ y (mod 2)`. In particular, at the canonical coordinate where `y` is even,
`H(x, -y)` is always even. -/
theorem theorem_1_3_parity (x y : Nat) :
    latticeCollapse x y % 2 = y % 2 := by
  unfold latticeCollapse
  have h3odd := pow_three_odd x
  have hpos : 1 ≤ 3 ^ x * (y + 1) := Nat.mul_pos (pow_three_pos x) (by omega)
  have hmod : (3 ^ x * (y + 1)) % 2 = (y + 1) % 2 := by
    rw [Nat.mul_mod, h3odd]; simp
  omega

/-- **Companion 2-Adic Matrix Bijection:**
`M(r, c) = (2r + 1) * 2^c` is a bijection `Nat × Nat ↔ Nat⁺`. -/
theorem oddMatrix_bijection (n : Nat) (hn : 0 < n) :
    let r := (oddPart n - 1) / 2
    let c := v2 n
    oddMatrix r c = n ∧ ∀ r' c', oddMatrix r' c' = n → r' = r ∧ c' = c := by
  have hodd := oddPart_odd hn
  have hmul := oddPart_mul_pow_v2 n
  refine ⟨?_, ?_⟩
  · unfold oddMatrix
    have h1 : 2 * ((oddPart n - 1) / 2) + 1 = oddPart n := by omega
    rw [h1, hmul]
  · intro r' c' h'
    unfold oddMatrix at h'
    have hcomm : n = 2 ^ c' * (2 * r' + 1) := by rw [← h', Nat.mul_comm]
    have hu := v2_unique hcomm (by omega)
    constructor <;> omega

end CollatzResearch
