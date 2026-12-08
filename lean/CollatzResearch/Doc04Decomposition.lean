import CollatzResearch.Basic
import CollatzResearch.Doc03StructuralDynamics

/-!
# Monograph 4: Unshifted Block Decomposition & Exact Countdown Popcount

Formal Lean 4 proofs of Theorems 4.1 through 4.5 from `docs/04-decomposition-and-popcount.md`.
-/

namespace CollatzResearch

theorem unshiftedStep_pos {u : Nat} (hu : 0 < u) : 0 < unshiftedStep u := by
  unfold unshiftedStep; omega

theorem iter_unshifted_pos {x : Nat} (hx : 0 < x) (t : Nat) :
    0 < iter unshiftedStep t x := by
  induction t with
  | zero => exact hx
  | succ t ih => rw [iter_succ_right]; exact unshiftedStep_pos ih

theorem unshiftedStep_formula {u : Nat} (hu : 0 < u) :
    unshiftedStep u = 2 ^ v2 u * (3 * oddPart u + 1) := by
  unfold unshiftedStep lsb
  have hne : u ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hu_eq := pow_v2_mul_oddPart u
  calc 3 * u + 2 ^ v2 u = 3 * (2 ^ v2 u * oddPart u) + 2 ^ v2 u * 1 := by
        rw [hu_eq, Nat.mul_one]
    _ = 2 ^ v2 u * (3 * oddPart u) + 2 ^ v2 u * 1 := by
        rw [Nat.mul_left_comm]
    _ = 2 ^ v2 u * (3 * oddPart u + 1) := by rw [← Nat.mul_add]

theorem oddPart_unshiftedStep {u : Nat} (hu : 0 < u) :
    oddPart (unshiftedStep u) = collatzOdd (oddPart u) := by
  rw [unshiftedStep_formula hu, oddPart_mul (Nat.two_pow_pos (v2 u)) (by omega)]
  have hpow : oddPart (2 ^ v2 u) = 1 :=
    (v2_unique (n := 2 ^ v2 u) (k := v2 u) (m := 1) (by simp) (by decide)).2
  rw [hpow, Nat.one_mul]
  rfl

/-- **Theorem 4.1 (Unshifted Collatz Equivalence):**
For any positive odd integer `x` and every step `t ≥ 0`, stripping trailing zeros from
`U_t = iter unshiftedStep t x` recovers `C^(t)(x)` identically. -/
theorem theorem_4_1_unshifted_equivalence {x : Nat} (hx_odd : x % 2 = 1) (t : Nat) :
    oddPart (iter unshiftedStep t x) = iter collatzOdd t x := by
  have hx_pos : 0 < x := by omega
  induction t with
  | zero =>
    simp only [iter]
    exact (v2_unique (n := x) (k := 0) (m := x) (by simp) hx_odd).2
  | succ t ih =>
    rw [iter_succ_right, iter_succ_right, oddPart_unshiftedStep (iter_unshifted_pos hx_pos t), ih]

/-- Coupled evolution of the active rightmost block `R_s` in Theorem 4.2:
`R_{s+1} = 3 R_s + LSB(G_non_rf * 3^s + R_s)`. -/
def rfEvolve (gNonRf r0 : Nat) : Nat → Nat
  | 0 => r0
  | s + 1 =>
    let rs := rfEvolve gNonRf r0 s
    3 * rs + lsb (gNonRf * 3 ^ s + rs)

/-- **Theorem 4.2 (Multi-Block Additive Decomposition Theorem):**
For any decomposition `x = G_non_rf + R_0`, the unshifted iterate separates identically
into the inert scaling `G_non_rf * 3^t` plus the active rightmost evolution `R_t`. -/
theorem theorem_4_2_block_decomposition (gNonRf r0 t : Nat) :
    iter unshiftedStep t (gNonRf + r0) = gNonRf * 3 ^ t + rfEvolve gNonRf r0 t := by
  induction t with
  | zero => simp [iter, rfEvolve]
  | succ t ih =>
    rw [iter_succ_right, ih]
    change 3 * (gNonRf * 3 ^ t + rfEvolve gNonRf r0 t) + lsb (gNonRf * 3 ^ t + rfEvolve gNonRf r0 t) =
      gNonRf * 3 ^ (t + 1) + (3 * rfEvolve gNonRf r0 t + lsb (gNonRf * 3 ^ t + rfEvolve gNonRf r0 t))
    have h3 : 3 * (gNonRf * 3 ^ t) = gNonRf * 3 ^ (t + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ t) 3, ← Nat.mul_assoc, Nat.mul_comm 3 gNonRf, Nat.mul_assoc]
    rw [Nat.mul_add, h3, Nat.add_assoc]

/-- **Theorem 4.3(1) (Unshifted Countdown Formula & Valuation):**
For `x = 2^k - 1` (`k ≥ 1`) and `0 ≤ s < k`,
`U_s = 3^s * 2^k - 2^s` and `v2(U_s) = s`. -/
theorem theorem_4_3_countdown {k s : Nat} (hs : s < k) :
    iter unshiftedStep s (2 ^ k - 1) = 3 ^ s * 2 ^ k - 2 ^ s ∧
    v2 (iter unshiftedStep s (2 ^ k - 1)) = s := by
  induction s with
  | zero =>
    simp only [iter, Nat.pow_zero, Nat.one_mul]
    refine ⟨trivial, ?_⟩
    have h2k : 2 ^ k % 2 = 0 := by
      have : k = (k - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hpos := Nat.two_pow_pos k
    exact v2_odd (by omega)
  | succ s ih =>
    have hs' : s < k := by omega
    rcases ih hs' with ⟨hu, hv⟩
    rw [iter_succ_right]
    have hpos_u : 0 < iter unshiftedStep s (2 ^ k - 1) := by
      apply iter_unshifted_pos
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hne : iter unshiftedStep s (2 ^ k - 1) ≠ 0 := by omega
    have hstep_eq : unshiftedStep (iter unshiftedStep s (2 ^ k - 1)) =
        3 * (3 ^ s * 2 ^ k - 2 ^ s) + 2 ^ s := by
      show 3 * iter unshiftedStep s (2 ^ k - 1) + lsb (iter unshiftedStep s (2 ^ k - 1)) = _
      unfold lsb
      rw [ite_eq_right (fun h => absurd h hne), hv, hu]
    rw [hstep_eq]
    have hle : 2 ^ s ≤ 3 ^ s * 2 ^ k := by
      have h1 : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ k ≤ 3 ^ s * 2 ^ k := Nat.le_mul_of_pos_left _ (pow_three_pos s)
      omega
    have hval : 3 * (3 ^ s * 2 ^ k - 2 ^ s) + 2 ^ s = 3 ^ (s + 1) * 2 ^ k - 2 ^ (s + 1) := by
      have h3 : 3 * (3 ^ s * 2 ^ k) = 3 ^ (s + 1) * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ s) 3, Nat.mul_assoc]
      have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ]; omega
      rw [Nat.mul_sub, h3, h2]
      have h3le : 3 * 2 ^ s ≤ 3 ^ (s + 1) * 2 ^ k := by
        have h1 : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have h2' : 3 ≤ 3 ^ (s + 1) := by
          calc 3 = 3 ^ 1 := by simp
            _ ≤ 3 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.mul_le_mul h2' h1
      omega
    refine ⟨hval, ?_⟩
    rw [hval]
    have hfact : 3 ^ (s + 1) * 2 ^ k - 2 ^ (s + 1) =
        2 ^ (s + 1) * (3 ^ (s + 1) * 2 ^ (k - (s + 1)) - 1) := by
      have hkpow : 2 ^ k = 2 ^ (s + 1) * 2 ^ (k - (s + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hkpow, Nat.mul_left_comm, Nat.mul_sub, Nat.mul_one]
    have hodd : (3 ^ (s + 1) * 2 ^ (k - (s + 1)) - 1) % 2 = 1 := by
      have h2ev : 2 ^ (k - (s + 1)) % 2 = 0 := by
        have : k - (s + 1) = (k - (s + 1) - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      have hpe : (3 ^ (s + 1) * 2 ^ (k - (s + 1))) % 2 = 0 := by
        rw [Nat.mul_mod, h2ev]; simp
      have hge1 : 1 ≤ 3 ^ (s + 1) * 2 ^ (k - (s + 1)) :=
        Nat.mul_pos (pow_three_pos (s + 1)) (Nat.two_pow_pos _)
      omega
    exact (v2_unique hfact hodd).1

/-- **Theorem 4.3(2) (Unshifted State at Step `k`):**
At `s = k` (`k ≥ 1`), `U_k = 2^k * (3^k - 1)` and `v2(U_k) = k + v2(3^k - 1) ≥ k + 1`. -/
theorem theorem_4_3_boundary {k : Nat} (hk : 1 ≤ k) :
    iter unshiftedStep k (2 ^ k - 1) = 2 ^ k * (3 ^ k - 1) ∧
    v2 (iter unshiftedStep k (2 ^ k - 1)) = k + v2 (3 ^ k - 1) ∧
    k + 1 ≤ v2 (iter unshiftedStep k (2 ^ k - 1)) := by
  have hk' : k = (k - 1) + 1 := by omega
  have hiter : iter unshiftedStep k (2 ^ k - 1) =
      unshiftedStep (iter unshiftedStep (k - 1) (2 ^ k - 1)) := by
    conv => lhs; arg 2; rw [hk']
    exact iter_succ_right unshiftedStep (k - 1) (2 ^ k - 1)
  rcases theorem_4_3_countdown (k := k) (s := k - 1) (by omega) with ⟨hu, hv⟩
  have hpos_u : 0 < iter unshiftedStep (k - 1) (2 ^ k - 1) := by
    apply iter_unshifted_pos
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hval : iter unshiftedStep k (2 ^ k - 1) = 2 ^ k * (3 ^ k - 1) := by
    rw [hiter]
    have hne : iter unshiftedStep (k - 1) (2 ^ k - 1) ≠ 0 := by omega
    have hstep_eq : unshiftedStep (iter unshiftedStep (k - 1) (2 ^ k - 1)) =
        3 * (3 ^ (k - 1) * 2 ^ k - 2 ^ (k - 1)) + 2 ^ (k - 1) := by
      show 3 * iter unshiftedStep (k - 1) (2 ^ k - 1) + lsb (iter unshiftedStep (k - 1) (2 ^ k - 1)) = _
      unfold lsb
      rw [ite_eq_right (fun h => absurd h hne), hv, hu]
    rw [hstep_eq]
    have h3 : 3 * (3 ^ (k - 1) * 2 ^ k) = 3 ^ k * 2 ^ k := by
      have : 3 ^ k = 3 * 3 ^ (k - 1) := by
        conv => lhs; rw [hk', Nat.pow_succ, Nat.mul_comm]
      rw [this, Nat.mul_assoc]
    have h2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
      conv => rhs; rw [hk', Nat.pow_succ, Nat.mul_comm]
    have hle : 2 ^ (k - 1) ≤ 3 ^ (k - 1) * 2 ^ k := by
      have h1 : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have h2' : 2 ^ k ≤ 3 ^ (k - 1) * 2 ^ k := Nat.le_mul_of_pos_left _ (pow_three_pos (k - 1))
      omega
    have h3le : 3 * 2 ^ (k - 1) ≤ 3 ^ k * 2 ^ k := by
      have h1 : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have h2' : 3 ≤ 3 ^ k := by
        calc 3 = 3 ^ 1 := by simp
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk
      exact Nat.mul_le_mul h2' h1
    rw [Nat.mul_sub, h3, Nat.mul_sub, Nat.mul_one, Nat.mul_comm (2 ^ k) (3 ^ k)]
    omega
  have hsub_pos : 0 < 3 ^ k - 1 := by
    have : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by simp
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hv_eq : v2 (2 ^ k * (3 ^ k - 1)) = k + v2 (3 ^ k - 1) :=
    v2_pow_two_mul k hsub_pos
  have hv_ge1 : 1 ≤ v2 (3 ^ k - 1) := by
    have hev : (3 ^ k - 1) % 2 = 0 := by
      have := pow_three_odd k; have := pow_three_pos k; omega
    have hhalf : 0 < (3 ^ k - 1) / 2 := by omega
    have h2eq : 3 ^ k - 1 = 2 * ((3 ^ k - 1) / 2) := by omega
    rw [h2eq, v2_two_mul hhalf]; omega
  refine ⟨hval, ?_, ?_⟩
  · rw [hval, hv_eq]
  · rw [hval, hv_eq]; omega

/-- **Theorem 4.4(1) (Exactness of Naive Independent Decomposition Before Collision):**
If `v2 (U_s(r0)) < v2 gNonRf` for all `s < t`, then the global LSB equals the local LSB at
every step `s < t`, and `rfEvolve gNonRf r0 t = iter unshiftedStep t r0` identically. -/
theorem theorem_4_4_exact_before_collision {gNonRf r0 t : Nat}
    (hg : 0 < gNonRf) (hr0 : 0 < r0)
    (hpre : ∀ s, s < t → v2 (iter unshiftedStep s r0) < v2 gNonRf) :
    rfEvolve gNonRf r0 t = iter unshiftedStep t r0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hpre' : ∀ s, s < t → v2 (iter unshiftedStep s r0) < v2 gNonRf :=
      fun s hs => hpre s (by omega)
    have hprev := ih hpre'
    rw [iter_succ_right]
    change 3 * rfEvolve gNonRf r0 t + lsb (gNonRf * 3 ^ t + rfEvolve gNonRf r0 t) =
      3 * iter unshiftedStep t r0 + lsb (iter unshiftedStep t r0)
    rw [hprev]
    have hlt : v2 (iter unshiftedStep t r0) < v2 gNonRf := hpre t (by omega)
    have hpos_r : 0 < iter unshiftedStep t r0 := iter_unshifted_pos hr0 t
    have hpos_g : 0 < gNonRf * 3 ^ t := Nat.mul_pos hg (pow_three_pos t)
    have hvg : v2 (gNonRf * 3 ^ t) = v2 gNonRf := by
      rw [v2_mul hg (pow_three_pos t), v2_odd (pow_three_odd t)]; omega
    have hv_sum : v2 (gNonRf * 3 ^ t + iter unshiftedStep t r0) =
        v2 (iter unshiftedStep t r0) := by
      rw [Nat.add_comm]
      exact v2_add_lt hpos_r hpos_g (by omega)
    unfold lsb
    have hne1 : gNonRf * 3 ^ t + iter unshiftedStep t r0 ≠ 0 := by omega
    have hne2 : iter unshiftedStep t r0 ≠ 0 := by omega
    simp only [hne1, hne2, ↓reduceIte, hv_sum]

/-- **Theorem 4.4(2) (No Collision Before Countdown Ends):**
When `r0 = 2^k - 1` (`k ≥ 1`) and `k < v2 gNonRf` (i.e. gap `g1 ≥ 1`), naive independent
decomposition is 100% exact through step `k`: `rfEvolve gNonRf (2^k - 1) k = 2^k * (3^k - 1)`. -/
theorem theorem_4_4_no_collision_during_countdown {gNonRf k : Nat}
    (hg : 0 < gNonRf) (hk : 1 ≤ k) (hgap : k < v2 gNonRf) :
    rfEvolve gNonRf (2 ^ k - 1) k = 2 ^ k * (3 ^ k - 1) := by
  have hr0 : 0 < 2 ^ k - 1 := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  rw [theorem_4_4_exact_before_collision hg hr0]
  · exact (theorem_4_3_boundary hk).1
  · intro s hs
    rw [(theorem_4_3_countdown hs).2]
    omega

/-- **Theorem 4.4(3) (Singleton Rightmost Block `k = 1` Valuation `v2(R_s) = 2s`):**
For `r0 = 1`, `iter unshiftedStep s 1 = 4^s` and `v2(iter unshiftedStep s 1) = 2s`. -/
theorem theorem_4_4_singleton_growth (s : Nat) :
    iter unshiftedStep s 1 = 4 ^ s ∧ v2 (iter unshiftedStep s 1) = 2 * s := by
  have hpow : ∀ s, 4 ^ s = 2 ^ (2 * s) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have : 2 * (s + 1) = 2 * s + 2 := by omega
      rw [Nat.pow_succ, ih, this, Nat.pow_add]
  induction s with
  | zero => simp [iter, v2_odd (n := 1) (by decide)]
  | succ s ih =>
    rcases ih with ⟨hu, hv⟩
    rw [iter_succ_right]
    have hpos : 0 < 4 ^ s := Nat.pow_pos (by omega)
    have hne : iter unshiftedStep s 1 ≠ 0 := by rw [hu]; omega
    have hstep_eq : unshiftedStep (iter unshiftedStep s 1) = 3 * 4 ^ s + 2 ^ (2 * s) := by
      show 3 * iter unshiftedStep s 1 + lsb (iter unshiftedStep s 1) = _
      unfold lsb
      rw [ite_eq_right (fun h => absurd h hne), hv, hu]
    rw [hstep_eq]
    have hval : 3 * 4 ^ s + 2 ^ (2 * s) = 4 ^ (s + 1) := by
      rw [← hpow s, Nat.pow_succ]; omega
    refine ⟨hval, ?_⟩
    rw [hval, hpow (s + 1), v2_pow_two]

/-- **Theorem 4.5 (Exact Countdown Popcount Formula):**
For any repunit `2^k - 1` (`k ≥ 1`) and any countdown step `1 ≤ s < k`:
`popcount(C^(s)(2^k - 1)) = popcount(3^s) + k - s - 1`.
At `s = k`, `popcount(C^(k)(2^k - 1)) = popcount(3^k) - 1`. -/
theorem theorem_4_5_countdown_popcount {k s : Nat} (_hs1 : 1 ≤ s) (hsk : s < k) :
    popcount (iter collatzOdd s (2 ^ k - 1)) = popcount (3 ^ s) + k - s - 1 := by
  rw [repunit_countdown_odd_iter k s hsk]
  have hpos3 := pow_three_pos s
  have hpos2 := Nat.two_pow_pos (k - s)
  have hsplit : 3 ^ s * 2 ^ (k - s) - 1 = (3 ^ s - 1) * 2 ^ (k - s) + (2 ^ (k - s) - 1) := by
    rw [Nat.sub_mul, Nat.one_mul]
    have hge : 2 ^ (k - s) ≤ 3 ^ s * 2 ^ (k - s) := Nat.le_mul_of_pos_left _ hpos3
    omega
  rw [hsplit, popcount_disjoint_add (k - s) (3 ^ s - 1) (2 ^ (k - s) - 1) (by omega),
      popcount_repunit]
  have hpop3 := popcount_odd_sub_one (pow_three_odd s)
  omega

theorem theorem_4_5_boundary_popcount {k : Nat} (hk : 1 ≤ k) :
    popcount (iter collatzOdd k (2 ^ k - 1)) = popcount (3 ^ k) - 1 := by
  rw [repunit_decay_step_k hk]
  have hmul := oddPart_mul_pow_v2 (3 ^ k - 1)
  have hpop_eq : popcount (oddPart (3 ^ k - 1)) = popcount (3 ^ k - 1) := by
    calc popcount (oddPart (3 ^ k - 1))
        = popcount (oddPart (3 ^ k - 1) * 2 ^ v2 (3 ^ k - 1)) := (popcount_mul_pow_two _ _).symm
      _ = popcount (3 ^ k - 1) := congrArg popcount hmul
  rw [hpop_eq]
  have hpop3 := popcount_odd_sub_one (pow_three_odd k)
  omega

end CollatzResearch
