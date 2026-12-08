import CollatzResearch.Basic
import CollatzResearch.Doc01Lattice

/-!
# Monograph 3: Binary Structural Dynamics Under the Odd Collatz Map

Formal Lean 4 proofs of Theorems 3.1 through 3.8 from `docs/03-structural-dynamics.md`.
-/

namespace CollatzResearch

/-- **Theorem 3.1 (The Right-k Countdown):**
If `x` is odd with `rk(x) = k ≥ 2`, then `v2(3x + 1) = 1` and `rk(C(x)) = k - 1`. -/
theorem theorem_3_1_right_k_countdown {x k : Nat} (hk : 2 ≤ k) (hrk : rk x = k) :
    v2 (3 * x + 1) = 1 ∧ rk (collatzOdd x) = k - 1 := by
  unfold rk at hrk
  have hcov := (theorem_1_1_lattice_coverage x k (by omega)).1
  have hy_even : ((x + 1) / 2 ^ k - 1) % 2 = 0 := by
    rw [← hrk]; exact theorem_1_1_canonical_even x
  let y := (x + 1) / 2 ^ k - 1
  have hx_eq : x = latticeVal k y := hcov.symm
  -- 3x + 1 = 2 * g(k - 1, 3y + 2)
  have hstep := theorem_1_2_lattice_step (x := k) (by omega) y
  have hx_odd : x % 2 = 1 := by rw [hx_eq]; exact theorem_1_1_odd_cols (by omega) y
  rw [← hx_eq, collatzShort_odd hx_odd] at hstep
  have hnext_odd : latticeVal (k - 1) (3 * y + 2) % 2 = 1 :=
    theorem_1_1_odd_cols (by omega) (3 * y + 2)
  have h3x1 : 3 * x + 1 = 2 ^ 1 * latticeVal (k - 1) (3 * y + 2) := by omega
  have hu := v2_unique h3x1 hnext_odd
  refine ⟨hu.1, ?_⟩
  unfold collatzOdd rk
  rw [hu.2, latticeVal_add_one]
  have hy3_odd : (3 * y + 2 + 1) % 2 = 1 := by omega
  exact (v2_unique (by rfl) hy3_odd).1

/-- **Theorem 3.2 (Alternating Annihilation):**
For `n ≥ 1`, let `x = (2^(2n) - 1) / 3`. Then `3 * x + 1 = 2^(2n)`,
`v2(3 * x + 1) = 2n`, and `C(x) = 1`. -/
theorem pow_four_sub_one_mod3 (n : Nat) : (2 ^ (2 * n) - 1) % 3 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos := Nat.two_pow_pos (2 * n)
    have h : 2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by
      have : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [this, Nat.pow_add]; simp; omega
    omega

theorem theorem_3_2_alternating_annihilation {n : Nat} (_hn : 1 ≤ n) :
    let x := (2 ^ (2 * n) - 1) / 3
    3 * x + 1 = 2 ^ (2 * n) ∧ v2 (3 * x + 1) = 2 * n ∧ collatzOdd x = 1 := by
  have hmod := pow_four_sub_one_mod3 n
  have hpos := Nat.two_pow_pos (2 * n)
  have h3x : 3 * ((2 ^ (2 * n) - 1) / 3) + 1 = 2 ^ (2 * n) := by omega
  refine ⟨h3x, ?_, ?_⟩
  · rw [h3x, v2_pow_two]
  · unfold collatzOdd
    have hu := v2_unique (n := 3 * ((2 ^ (2 * n) - 1) / 3) + 1) (k := 2 * n) (m := 1)
      (by rw [h3x, Nat.mul_one]) (by decide)
    exact hu.2

/-- **Theorem 3.3 (The `rk = 1` Division Law):**
Complete residue-class classification modulo 16 when `rk(x) = 1`. -/
theorem theorem_3_3_rk1_gap_ge2 {x : Nat} (h : x % 8 = 1) :
    v2 (3 * x + 1) = 2 := by
  have hdecomp : 3 * x + 1 = 2 ^ 2 * ((3 * x + 1) / 4) := by omega
  have hodd : ((3 * x + 1) / 4) % 2 = 1 := by omega
  exact (v2_unique hdecomp hodd).1

theorem theorem_3_3_rk1_b2_ge2 {x : Nat} (h : x % 16 = 13) :
    v2 (3 * x + 1) = 3 := by
  have hdecomp : 3 * x + 1 = 2 ^ 3 * ((3 * x + 1) / 8) := by omega
  have hodd : ((3 * x + 1) / 8) % 2 = 1 := by omega
  exact (v2_unique hdecomp hodd).1

theorem theorem_3_3_rk1_alternating_tail {x : Nat} (h : x % 16 = 5) :
    4 ≤ v2 (3 * x + 1) := by
  have hpos : 0 < (3 * x + 1) / 16 := by omega
  have hdecomp : 3 * x + 1 = 2 ^ 4 * ((3 * x + 1) / 16) := by omega
  rw [hdecomp, v2_pow_two_mul 4 hpos]
  omega

/-- **Theorem 3.4 (Pure Repunit First-Step Structure):**
For `k ≥ 2`, `v2(3(2^k - 1) + 1) = 1`, `C(2^k - 1) = 3 * 2^(k-1) - 1 = 2^k + (2^(k-1) - 1)`,
and `rk(C(2^k - 1)) = k - 1`. -/
theorem theorem_3_4_repunit_first_step {k : Nat} (hk : 2 ≤ k) :
    v2 (3 * (2 ^ k - 1) + 1) = 1 ∧
    collatzOdd (2 ^ k - 1) = 3 * 2 ^ (k - 1) - 1 ∧
    3 * 2 ^ (k - 1) - 1 = 2 ^ k + (2 ^ (k - 1) - 1) ∧
    rk (collatzOdd (2 ^ k - 1)) = k - 1 := by
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have hpos := Nat.two_pow_pos (k - 1)
  have h2ge : 2 ≤ 2 ^ (k - 1) := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3x : 3 * (2 ^ k - 1) + 1 = 2 ^ 1 * (3 * 2 ^ (k - 1) - 1) := by omega
  have hodd : (3 * 2 ^ (k - 1) - 1) % 2 = 1 := by
    have hev : 2 ^ (k - 1) % 2 = 0 := by
      have : k - 1 = (k - 2) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    omega
  have hu := v2_unique h3x hodd
  refine ⟨hu.1, hu.2, by omega, ?_⟩
  unfold collatzOdd rk
  rw [hu.2]
  have hadd1 : 3 * 2 ^ (k - 1) - 1 + 1 = 2 ^ (k - 1) * 3 := by omega
  rw [hadd1]
  exact (v2_unique (by rfl) (by decide)).1

/-- **Theorem 3.5 (Repunit Convergence Equivalence):**
The Collatz Conjecture on odd integers is logically equivalent to:
(1) every odd `x > 1` eventually reaches some repunit `2^m - 1` (`m ≥ 1`), AND
(2) every repunit `2^k - 1` (`k ≥ 2`) eventually reaches a strictly smaller repunit `2^m - 1` (`1 ≤ m < k`). -/
theorem theorem_3_5_repunit_equivalence :
    (∀ x, x % 2 = 1 → ∃ t, iter collatzOdd t x = 1) ↔
    ((∀ x, 1 < x → x % 2 = 1 → ∃ t m, 1 ≤ m ∧ iter collatzOdd t x = 2 ^ m - 1) ∧
     (∀ k, 2 ≤ k → ∃ t m, 1 ≤ m ∧ m < k ∧ iter collatzOdd t (2 ^ k - 1) = 2 ^ m - 1)) := by
  constructor
  · intro hCol
    refine ⟨?_, ?_⟩
    · intro x _ hx
      rcases hCol x hx with ⟨t, ht⟩
      exact ⟨t, 1, by omega, by simpa using ht⟩
    · intro k hk
      have hodd : (2 ^ k - 1) % 2 = 1 := by
        have h2k : 2 ^ k % 2 = 0 := by
          have : k = (k - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
        have := Nat.two_pow_pos k
        omega
      rcases hCol (2 ^ k - 1) hodd with ⟨t, ht⟩
      exact ⟨t, 1, by omega, by omega, by simpa using ht⟩
  · rintro ⟨hReach, hDesc⟩
    -- Strong induction on k proves every repunit 2^k - 1 (k ≥ 1) reaches 1.
    have hRep : ∀ k, 1 ≤ k → ∃ t, iter collatzOdd t (2 ^ k - 1) = 1 := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        by_cases hk1 : k = 1
        · subst hk1; exact ⟨0, by simp [iter]⟩
        · have hk2 : 2 ≤ k := by omega
          rcases hDesc k hk2 with ⟨t1, m, hm1, hmlt, hhit⟩
          rcases ih m hmlt hm1 with ⟨t2, hhit2⟩
          refine ⟨t1 + t2, ?_⟩
          rw [iter_add, hhit, hhit2]
    intro x hx
    by_cases hx1 : x = 1
    · subst hx1; exact ⟨0, rfl⟩
    · have hgt : 1 < x := by omega
      rcases hReach x hgt hx with ⟨t1, m, hm1, hhit⟩
      rcases hRep m hm1 with ⟨t2, hhit2⟩
      refine ⟨t1 + t2, ?_⟩
      rw [iter_add, hhit, hhit2]

/-- Helper: during the countdown `0 ≤ s < k`, `iter collatzOdd s (2^k - 1) = 3^s * 2^(k - s) - 1`. -/
theorem repunit_countdown_odd_iter (k s : Nat) (hs : s < k) :
    iter collatzOdd s (2 ^ k - 1) = 3 ^ s * 2 ^ (k - s) - 1 := by
  induction s with
  | zero => simp [iter]
  | succ s ih =>
    have hs' : s < k := by omega
    rw [iter_succ_right, ih hs']
    have hks : 1 ≤ k - s := by omega
    have hks2 : 2 ≤ k - s := by omega
    have h2pow : 2 ^ (k - s) = 2 * 2 ^ (k - (s + 1)) := by
      have : k - s = (k - (s + 1)) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    have hpos3 := pow_three_pos s
    have hpos2 := Nat.two_pow_pos (k - (s + 1))
    have hprod_pos : 1 ≤ 3 ^ s * 2 ^ (k - (s + 1)) := Nat.mul_pos hpos3 hpos2
    have h3s1 : 3 ^ (s + 1) = 3 * 3 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    have hstep : 3 * (3 ^ s * 2 ^ (k - s) - 1) + 1 =
        2 ^ 1 * (3 ^ (s + 1) * 2 ^ (k - (s + 1)) - 1) := by
      rw [h2pow, h3s1]
      have hmul : 3 * (3 ^ s * (2 * 2 ^ (k - (s + 1)))) =
          2 * (3 * 3 ^ s * 2 ^ (k - (s + 1))) := by
        rw [Nat.mul_left_comm (3 ^ s) 2, ← Nat.mul_assoc, Nat.mul_comm 3 2,
            Nat.mul_assoc, Nat.mul_assoc]
      have hge1 : 1 ≤ 3 ^ s * (2 * 2 ^ (k - (s + 1))) :=
        Nat.mul_pos hpos3 (by omega)
      have hge2 : 1 ≤ 3 * 3 ^ s * 2 ^ (k - (s + 1)) :=
        Nat.mul_pos (by omega) hpos2
      omega
    have hodd : (3 ^ (s + 1) * 2 ^ (k - (s + 1)) - 1) % 2 = 1 := by
      have hev : 2 ^ (k - (s + 1)) % 2 = 0 := by
        have : k - (s + 1) = (k - (s + 1) - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      have hpe : (3 ^ (s + 1) * 2 ^ (k - (s + 1))) % 2 = 0 := by
        rw [Nat.mul_mod, hev]; simp
      have hge : 1 ≤ 3 ^ (s + 1) * 2 ^ (k - (s + 1)) :=
        Nat.mul_pos (pow_three_pos (s + 1)) hpos2
      omega
    exact (v2_unique hstep hodd).2

theorem oddPart_two : oddPart 2 = 1 :=
  (v2_unique (n := 2) (k := 1) (m := 1) (by decide) (by decide)).2

/-- Helper: at step `k` (`k ≥ 1`), `iter collatzOdd k (2^k - 1) = oddPart (3^k - 1)`. -/
theorem repunit_decay_step_k {k : Nat} (hk : 1 ≤ k) :
    iter collatzOdd k (2 ^ k - 1) = oddPart (3 ^ k - 1) := by
  have hk' : k = (k - 1) + 1 := by omega
  have hiter : iter collatzOdd k (2 ^ k - 1) = collatzOdd (iter collatzOdd (k - 1) (2 ^ k - 1)) := by
    conv => lhs; arg 2; rw [hk']
    exact iter_succ_right collatzOdd (k - 1) (2 ^ k - 1)
  rw [hiter, repunit_countdown_odd_iter k (k - 1) (by omega)]
  have h1 : k - (k - 1) = 1 := by omega
  rw [h1]
  unfold collatzOdd
  have hpos := pow_three_pos (k - 1)
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv => lhs; rw [hk', Nat.pow_succ, Nat.mul_comm]
  have heq : 3 * (3 ^ (k - 1) * 2 ^ 1 - 1) + 1 = 2 * (3 ^ k - 1) := by
    rw [h3k]; simp; omega
  rw [heq]
  have hsub_pos : 0 < 3 ^ k - 1 := by
    have : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by simp
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  rw [oddPart_mul (by decide) hsub_pos, oddPart_two, Nat.one_mul]

/-- **Theorem 3.6 (Repunit Odd–Even Pairing Theorem):**
For every odd integer `k ≥ 3`, the odd Collatz trajectories starting at `2^k - 1`
and `2^(k + 1) - 1` coalesce identically at odd step `k + 1`:
`C^(k+1)(2^k - 1) = C^(k+1)(2^(k+1) - 1) = oddPart(3^(k+1) - 1)`. -/
theorem theorem_3_6_repunit_odd_even_pairing {k : Nat} (hk : 3 ≤ k) (hodd : k % 2 = 1) :
    iter collatzOdd (k + 1) (2 ^ k - 1) = oddPart (3 ^ (k + 1) - 1) ∧
    iter collatzOdd (k + 1) (2 ^ (k + 1) - 1) = oddPart (3 ^ (k + 1) - 1) := by
  have heven := repunit_decay_step_k (k := k + 1) (by omega)
  refine ⟨?_, heven⟩
  rw [iter_succ_right, repunit_decay_step_k (k := k) (by omega)]
  have hv := v2_three_pow_odd_sub_one hodd
  have hodd_part : oddPart (3 ^ k - 1) = (3 ^ k - 1) / 2 := by
    unfold oddPart; rw [hv]
  rw [hodd_part]
  unfold collatzOdd
  have hmod4 := pow_three_mod4_odd hodd
  have hge3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by simp
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h3k1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hstep : 3 * ((3 ^ k - 1) / 2) + 1 = (3 ^ (k + 1) - 1) / 2 := by omega
  rw [hstep]
  -- Show oddPart ((3^(k+1) - 1) / 2) = oddPart (3^(k+1) - 1)
  have hev_num : (3 ^ (k + 1) - 1) % 2 = 0 := by
    have := pow_three_odd (k + 1)
    have := pow_three_pos (k + 1)
    omega
  have hpos_half : 0 < (3 ^ (k + 1) - 1) / 2 := by
    have : 9 ≤ 3 ^ (k + 1) := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h2eq : 3 ^ (k + 1) - 1 = 2 * ((3 ^ (k + 1) - 1) / 2) := by omega
  conv => rhs; rw [h2eq]
  rw [oddPart_mul (by decide) hpos_half, oddPart_two, Nat.one_mul]

/-- **Theorem 3.7(1) (No Odd Preimages of Even Repunits):**
For even `k ≥ 2`, `2^k - 1` has no odd Collatz preimages: `3x + 1 ≠ (2^k - 1) * 2^v`. -/
theorem theorem_3_7_even_repunit_no_preimage {k : Nat} (hev : k % 2 = 0) (x v : Nat) :
    3 * x + 1 ≠ (2 ^ k - 1) * 2 ^ v := by
  have hk : k = 2 * (k / 2) := by omega
  have hdvd : (2 ^ k - 1) % 3 = 0 := by
    rw [hk]; exact pow_four_sub_one_mod3 (k / 2)
  have hmul : ((2 ^ k - 1) * 2 ^ v) % 3 = 0 := by
    rw [Nat.mul_mod, hdvd]; simp
  omega

/-- **Theorem 3.7(2) (Exact Preimage Formula & All-Singleton Structure for Odd Repunits):**
For odd `k ≥ 1` and even `v ≥ 2`:
1. `x = ((2^k - 1) * 2^v - 1) / 3` satisfies `3x + 1 = (2^k - 1) * 2^v` and `C(x) = 2^k - 1`.
2. `x = 2^(v + 1) * ((2^(k - 1) - 1) / 3) + (2^v - 1) / 3`.
3. Every preimage has zero adjacent `1`-bits (`x &&& (x >>> 1) = 0`), i.e., all blocks are singletons! -/
theorem alternating_no_adj_ones (m : Nat) :
    let a := (2 ^ (2 * m) - 1) / 3
    a &&& (a >>> 1) = 0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    dsimp only at ih ⊢
    have hm := pow_four_sub_one_mod3 m
    have hpos := Nat.two_pow_pos (2 * m)
    have hrec : (2 ^ (2 * (m + 1)) - 1) / 3 = 4 * ((2 ^ (2 * m) - 1) / 3) + 1 := by
      have h4 : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
        have : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [this, Nat.pow_add]; simp; omega
      omega
    rw [hrec]
    let a := (2 ^ (2 * m) - 1) / 3
    show (4 * a + 1) &&& ((4 * a + 1) >>> 1) = 0
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
    have hbit0 : (4 * a + 1).testBit 0 = true := by
      rw [Nat.testBit_zero]; simp only [decide_eq_true_eq]; omega
    have hbit1 : (4 * a + 1).testBit 1 = false := by
      rw [Nat.testBit_succ, Nat.testBit_zero]
      have : (4 * a + 1) / 2 = 2 * a := by omega
      rw [this]; simp
    have hbit_ge2 : ∀ j, (4 * a + 1).testBit (j + 2) = a.testBit j := by
      intro j
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have : (4 * a + 1) / 2 / 2 = a := by omega
      rw [this]
    cases i with
    | zero => simp [hbit0, hbit1]
    | succ i =>
      cases i with
      | zero => simp [hbit1]
      | succ j =>
        have h1 : (4 * a + 1).testBit (j + 2) = a.testBit j := hbit_ge2 j
        have h2 : (4 * a + 1).testBit (1 + (j + 2)) = a.testBit (1 + j) := by
          have : 1 + (j + 2) = (1 + j) + 2 := by omega
          rw [this, hbit_ge2]
        rw [h1, h2]
        have hih := congrArg (fun z => z.testBit j) ih
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at hih
        exact hih

theorem theorem_3_7_odd_repunit_preimage {k v : Nat} (hk : k % 2 = 1) (hv : v % 2 = 0) (hv2 : 2 ≤ v) :
    let x := ((2 ^ k - 1) * 2 ^ v - 1) / 3
    3 * x + 1 = (2 ^ k - 1) * 2 ^ v ∧
    collatzOdd x = 2 ^ k - 1 ∧
    x = 2 ^ (v + 1) * ((2 ^ (k - 1) - 1) / 3) + (2 ^ v - 1) / 3 ∧
    x &&& (x >>> 1) = 0 := by
  have hk_ev : (k - 1) = 2 * ((k - 1) / 2) := by omega
  have hv_ev : v = 2 * (v / 2) := by omega
  have hd_k : (2 ^ (k - 1) - 1) % 3 = 0 := by rw [hk_ev]; exact pow_four_sub_one_mod3 _
  have hd_v : (2 ^ v - 1) % 3 = 0 := by rw [hv_ev]; exact pow_four_sub_one_mod3 _
  have hpos_k1 := Nat.two_pow_pos (k - 1)
  have hpos_v := Nat.two_pow_pos v
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have hnum_split : (2 ^ k - 1) * 2 ^ v - 1 =
      2 ^ (v + 1) * (2 ^ (k - 1) - 1) + (2 ^ v - 1) := by
    have h2v1 : 2 ^ (v + 1) = 2 * 2 ^ v := by rw [Nat.pow_succ]; omega
    rw [h2k, h2v1, Nat.sub_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_one]
    have hcomm : 2 * 2 ^ (k - 1) * 2 ^ v = 2 * 2 ^ v * 2 ^ (k - 1) := by
      rw [Nat.mul_right_comm]
    rw [hcomm]
    have hge : 2 * 2 ^ v ≤ 2 * 2 ^ v * 2 ^ (k - 1) := Nat.le_mul_of_pos_right _ hpos_k1
    omega
  have h3x : 3 * (((2 ^ k - 1) * 2 ^ v - 1) / 3) + 1 = (2 ^ k - 1) * 2 ^ v := by
    have hmod3 : ((2 ^ k - 1) * 2 ^ v - 1) % 3 = 0 := by
      rw [hnum_split, Nat.add_mod, Nat.mul_mod, hd_k, hd_v]; simp
    have hge1 : 1 ≤ (2 ^ k - 1) * 2 ^ v := by
      have h2kge : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.mul_pos (by omega) hpos_v
    omega
  have hsplit_x : ((2 ^ k - 1) * 2 ^ v - 1) / 3 =
      2 ^ (v + 1) * ((2 ^ (k - 1) - 1) / 3) + (2 ^ v - 1) / 3 := by
    have h3rhs : 3 * (2 ^ (v + 1) * ((2 ^ (k - 1) - 1) / 3) + (2 ^ v - 1) / 3) =
        (2 ^ k - 1) * 2 ^ v - 1 := by
      rw [hnum_split, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ (v + 1)), Nat.mul_assoc]
      have h1 : 3 * ((2 ^ (k - 1) - 1) / 3) = 2 ^ (k - 1) - 1 := by omega
      have h2 : 3 * ((2 ^ v - 1) / 3) = 2 ^ v - 1 := by omega
      rw [h1, h2]
    omega
  have hcol : collatzOdd (((2 ^ k - 1) * 2 ^ v - 1) / 3) = 2 ^ k - 1 := by
    unfold collatzOdd
    rw [h3x]
    have hrep_odd : (2 ^ k - 1) % 2 = 1 := by
      have h2k_ev : 2 ^ k % 2 = 0 := by rw [h2k]; omega
      have : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      omega
    exact (v2_unique (by rw [Nat.mul_comm]) hrep_odd).2
  refine ⟨h3x, hcol, hsplit_x, ?_⟩
  rw [hsplit_x]
  -- Disjoint bit ranges: lower part < 2^(v-1) (bits 0..v-2), upper part shifted by v+1 (bits ≥ v+1),
  -- leaving bits v-1 and v strictly 0!
  let hi := (2 ^ (k - 1) - 1) / 3
  let lo := (2 ^ v - 1) / 3
  have hhi_adj : hi &&& (hi >>> 1) = 0 := by
    show ((2 ^ (k - 1) - 1) / 3) &&& (((2 ^ (k - 1) - 1) / 3) >>> 1) = 0
    rw [hk_ev]; exact alternating_no_adj_ones _
  have hlo_adj : lo &&& (lo >>> 1) = 0 := by
    show ((2 ^ v - 1) / 3) &&& (((2 ^ v - 1) / 3) >>> 1) = 0
    rw [hv_ev]; exact alternating_no_adj_ones _
  have hlo_lt : lo < 2 ^ (v - 1) := by
    have h2v : 2 ^ v = 2 * 2 ^ (v - 1) := by
      have : v = (v - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    have hpos_v1 := Nat.two_pow_pos (v - 1)
    show (2 ^ v - 1) / 3 < 2 ^ (v - 1)
    omega
  have hlo_lt2 : lo < 2 ^ (v + 1) := by
    have : 2 ^ (v - 1) ≤ 2 ^ (v + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hbit_sum : ∀ i, (2 ^ (v + 1) * hi + lo).testBit i =
      if i < v + 1 then lo.testBit i else hi.testBit (i - (v + 1)) := by
    intro i
    have hdiv : ∀ j, (2 ^ (v + 1) * hi + lo) / 2 ^ j =
        if j < v + 1 then 2 ^ (v + 1 - j) * hi + lo / 2 ^ j else hi / 2 ^ (j - (v + 1)) := by
      intro j
      by_cases hj : j < v + 1
      · simp [hj]
        have hpow : 2 ^ (v + 1) = 2 ^ (v + 1 - j) * 2 ^ j := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mul_right_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j),
            Nat.add_comm]
      · simp [hj]
        have hpow : 2 ^ j = 2 ^ (v + 1) * 2 ^ (j - (v + 1)) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.mul_comm (2 ^ (v + 1)) hi,
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos (v + 1)), Nat.div_eq_of_lt hlo_lt2,
            Nat.zero_add]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    split
    · rename_i hi_lt
      have h2pos : 2 ^ (v + 1 - i) % 2 = 0 := by
        have : v + 1 - i = (v - i) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      simp [Nat.add_mod, Nat.mul_mod, h2pos]
    · rfl
  have hlo_hi_zero : ∀ i, v - 1 ≤ i → lo.testBit i = false := by
    intro i hi_ge
    apply Nat.testBit_lt_two_pow
    calc lo < 2 ^ (v - 1) := hlo_lt
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi_ge
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
  change ((2 ^ (v + 1) * hi + lo).testBit i && (2 ^ (v + 1) * hi + lo).testBit (1 + i)) = false
  rw [hbit_sum i, hbit_sum (1 + i)]
  by_cases h1 : i < v - 1
  · have ha : i < v + 1 := by omega
    have hb : 1 + i < v + 1 := by omega
    simp only [ha, hb, ↓reduceIte]
    have hih := congrArg (fun z => z.testBit i) hlo_adj
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at hih
    exact hih
  · by_cases h2 : i < v + 1
    · simp only [h2, ↓reduceIte]
      have hz : lo.testBit i = false := hlo_hi_zero i (by omega)
      simp [hz]
    · have ha : ¬ (i < v + 1) := h2
      have hb : ¬ (1 + i < v + 1) := by omega
      simp only [ha, hb, ↓reduceIte]
      have hsub : 1 + i - (v + 1) = 1 + (i - (v + 1)) := by omega
      rw [hsub]
      have hih := congrArg (fun z => z.testBit (i - (v + 1))) hhi_adj
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at hih
      exact hih

/-- **Theorem 3.8 (Complete 2-Adic Alternation of Pure Isolated Blocks via LTE):**
For `k ≥ 2` and `s ≥ 1`, `rk(3^s * (2^k - 1))` is completely determined by the parity of `s`
and comparison of `v2(s / 2) + 3` with `k`. -/
theorem theorem_3_8_odd_s {k s : Nat} (hk : 2 ≤ k) (hodd : s % 2 = 1) :
    rk (3 ^ s * (2 ^ k - 1)) = 1 := by
  unfold rk
  have hpos3 := pow_three_pos s
  have hpos2 := Nat.two_pow_pos k
  have hge3 : 3 ≤ 3 ^ s := by
    calc 3 = 3 ^ 1 := by simp
      _ ≤ 3 ^ s := Nat.pow_le_pow_right (by omega) (by omega)
  have hrewrite : 3 ^ s * (2 ^ k - 1) + 1 = 3 ^ s * 2 ^ k - (3 ^ s - 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    have hge : 3 ^ s ≤ 3 ^ s * 2 ^ k := Nat.le_mul_of_pos_right _ hpos2
    omega
  rw [hrewrite]
  have hlt : 3 ^ s - 1 < 3 ^ s * 2 ^ k := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have : 3 ^ s * 2 ≤ 3 ^ s * 2 ^ k := Nat.mul_le_mul_left _ this
    omega
  have hva : v2 (3 ^ s * 2 ^ k) = k := by
    rw [Nat.mul_comm, v2_pow_two_mul k hpos3, v2_odd (pow_three_odd s)]; omega
  have hvb : v2 (3 ^ s - 1) = 1 := v2_three_pow_odd_sub_one hodd
  rw [v2_sub_lt hlt (by omega) (by omega), hvb]

theorem theorem_3_8_even_s {k m : Nat} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (v2 m + 3 < k → rk (3 ^ (2 * m) * (2 ^ k - 1)) = v2 m + 3) ∧
    (k < v2 m + 3 → rk (3 ^ (2 * m) * (2 ^ k - 1)) = k) ∧
    (v2 m + 3 = k → k + 1 ≤ rk (3 ^ (2 * m) * (2 ^ k - 1))) := by
  have hpos3 := pow_three_pos (2 * m)
  have hpos2 := Nat.two_pow_pos k
  have hge9 : 9 ≤ 3 ^ (2 * m) := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  have hrewrite : 3 ^ (2 * m) * (2 ^ k - 1) + 1 = 3 ^ (2 * m) * 2 ^ k - (3 ^ (2 * m) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    have hge : 3 ^ (2 * m) ≤ 3 ^ (2 * m) * 2 ^ k := Nat.le_mul_of_pos_right _ hpos2
    omega
  have hlt : 3 ^ (2 * m) - 1 < 3 ^ (2 * m) * 2 ^ k := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have : 3 ^ (2 * m) * 2 ≤ 3 ^ (2 * m) * 2 ^ k := Nat.mul_le_mul_left _ this
    omega
  have hva : v2 (3 ^ (2 * m) * 2 ^ k) = k := by
    rw [Nat.mul_comm, v2_pow_two_mul k hpos3, v2_odd (pow_three_odd (2 * m))]; omega
  have hvb : v2 (3 ^ (2 * m) - 1) = v2 m + 3 := v2_three_pow_even_sub_one hm
  refine ⟨?_, ?_, ?_⟩
  · intro h; unfold rk; rw [hrewrite, v2_sub_lt hlt (by omega) (by omega), hvb]
  · intro h; unfold rk; rw [hrewrite, v2_sub_gt hlt (by omega) (by omega), hva]
  · intro h; unfold rk; rw [hrewrite]
    have heq := v2_sub_eq hlt (by omega) (by omega)
    omega

end CollatzResearch
