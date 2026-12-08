import CollatzResearch.Basic
import CollatzResearch.Doc01Lattice
import CollatzResearch.Doc03StructuralDynamics
import CollatzResearch.Doc06LatticePhaseErgodicity

/-!
# Monograph 7: Dual Lattice `m`-Cycle Theory, Baker-Free Repunit Exclusions & Steiner 1-Cycle Proof

Formal Lean 4 proofs of:
- **Theorem 7.1**: The Exact Dual Lattice `m`-Cycle Identity for arbitrary `m ≥ 1`:
  `(2^(K + L) - 3^K) * (y_0 + 1) = ∑_{i=0}^{m-1} 3^(K - K_{i+1}) * 2^(S_i + k_i - k_0) * (2^{l_i} - 1)`,
  plus specializations to `m = 1` and `m = 2`.
- **Theorem 7.2**: Unconditional, Baker-free cycle exclusions:
  (a) No multiple of `3` (hence no even repunit `2^(2j) - 1`) lies on ANY cycle of ANY length.
  (b) Every odd repunit `2^k - 1` (`k ≥ 3`) on any cycle is preceded by even `v ≥ 2` and forces
      `l_0 = 1`, `rk(t_1) = 1`, `l_1 = v2(k + 1)`.
  (c) No repunit `2^k - 1` (`k ≥ 2`) lies on ANY 1-cycle (Baker-free via LTE!).
  (d) No repunit `2^k - 1` (`k ≥ 2`) lies on ANY 2-cycle (Baker-free via LTE!).
- **Theorem 7.3**: Unconditional pure-`Nat` exclusion of ALL non-trivial Collatz 1-cycles
  for `2 ≤ k ≤ 15600` (past the Laurent–Mignotte–Nesterenko 1995 crossover `k ≈ 11800`!)
  via a 2-inequality convergent-determinant certificate (`3^15601 < 2^24727`, `2^50508 < 3^31867`)
  and a pure-`Nat` Bernoulli lemma.
- **Theorem 7.4**: Steiner's (1977) 1-Cycle Theorem, rigorously reducing global non-existence
  of non-trivial 1-cycles to Laurent–Mignotte–Nesterenko (1995) Corollary 2 for `k > 15600`.
- **Theorem 7.5**: Exact Lattice `m`-Cycle Phase Height Bounds.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace CollatzResearch

private theorem pow_strict_mono {a b m : Nat} (hm : 0 < m) (hab : a < b) : a ^ m < b ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hab
    | succ m' =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_lt (ih (by omega)) hab

/-! ## Section 1: Dual Lattice `m`-Cycle Equation for Arbitrary `m ≥ 1` -/

/-- Total upward steps `K = ∑ k_i` across a list of lattice phases `(k_i, l_i)`. -/
def sumK : List (Nat × Nat) → Nat
  | [] => 0
  | (k, _) :: rest => k + sumK rest

/-- Total downward halvings `L = ∑ l_i` across a list of lattice phases `(k_i, l_i)`. -/
def sumL : List (Nat × Nat) → Nat
  | [] => 0
  | (_, l) :: rest => l + sumL rest

/-- Unshifted dual lattice RHS `∑_{i=0}^{m-1} 3^(K - K_{i+1}) * 2^(S_i + k_i) * (2^{l_i} - 1)`
defined recursively along the phase list. -/
def dualChainRHS : List (Nat × Nat) → Nat
  | [] => 0
  | (k, l) :: rest =>
    3 ^ sumK rest * 2 ^ k * (2 ^ l - 1) + 2 ^ (k + l) * dualChainRHS rest

/-- Shifted (canonical) Dual Lattice `m`-Cycle RHS, dividing out `2^{k_0}`:
for `(k_0, l_0) :: rest`, equals `3^(sumK rest) * (2^{l_0} - 1) + 2^{l_0} * dualChainRHS rest`. -/
def dualLatticeCycleRHS : List (Nat × Nat) → Nat
  | [] => 0
  | (_, l0) :: rest =>
    3 ^ sumK rest * (2 ^ l0 - 1) + 2 ^ l0 * dualChainRHS rest

theorem dualChainRHS_eq_mul_pow_k0 (k0 l0 : Nat) (rest : List (Nat × Nat)) :
    dualChainRHS ((k0, l0) :: rest) = 2 ^ k0 * dualLatticeCycleRHS ((k0, l0) :: rest) := by
  unfold dualChainRHS dualLatticeCycleRHS
  rw [Nat.mul_add, Nat.pow_add, Nat.mul_assoc (2 ^ k0) (2 ^ l0), Nat.mul_assoc (3 ^ sumK rest),
      Nat.mul_left_comm (3 ^ sumK rest) (2 ^ k0)]

/-- A sequence of odd local minima `t_0 → t_1 → ... → t_m` realizing lattice phases `phases`. -/
def IsLatticeChain : List (Nat × Nat) → Nat → Nat → Prop
  | [], tStart, tEnd => tStart = tEnd
  | (k, l) :: rest, tStart, tEnd =>
    ∃ y tNext,
      1 ≤ k ∧ 1 ≤ l ∧
      tStart = latticeVal k y ∧
      2 ^ l * tNext = 3 ^ k * (y + 1) - 1 ∧
      IsLatticeChain rest tNext tEnd

/-- Exact one-phase `t + 1` relation:
if `tStart = 2^k(y + 1) - 1` and `2^l * tNext = 3^k(y + 1) - 1`, then
`2^(k + l) * (tNext + 1) = 3^k * (tStart + 1) + 2^k * (2^l - 1)`. -/
theorem lattice_phase_add_one_eq {k l y tStart tNext : Nat}
    (ht : tStart = latticeVal k y)
    (hstep : 2 ^ l * tNext = 3 ^ k * (y + 1) - 1) :
    2 ^ (k + l) * (tNext + 1) = 3 ^ k * (tStart + 1) + 2 ^ k * (2 ^ l - 1) := by
  have ht1 : tStart + 1 = 2 ^ k * (y + 1) := by rw [ht]; exact latticeVal_add_one k y
  have hpos3 : 1 ≤ 3 ^ k * (y + 1) := Nat.mul_pos (pow_three_pos k) (by omega)
  have hpos2l : 1 ≤ 2 ^ l := Nat.two_pow_pos l
  have hlhs : 2 ^ (k + l) * (tNext + 1) = 2 ^ k * (2 ^ l * tNext + 2 ^ l) := by
    rw [Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_add]
  rw [hlhs, hstep, ht1, Nat.mul_left_comm (3 ^ k) (2 ^ k), ← Nat.mul_add]
  congr 1
  omega

/-- **Theorem 7.1(a) (General Dual Lattice Chain Identity for Arbitrary `m` Phases):**
Along any valid lattice chain `tStart → ... → tEnd` with phases `phases`:
`2^(K + L) * (tEnd + 1) = 3^K * (tStart + 1) + dualChainRHS phases`. -/
theorem theorem_7_1_dual_chain_identity (phases : List (Nat × Nat)) (tStart tEnd : Nat)
    (hchain : IsLatticeChain phases tStart tEnd) :
    2 ^ (sumK phases + sumL phases) * (tEnd + 1) =
    3 ^ sumK phases * (tStart + 1) + dualChainRHS phases := by
  induction phases generalizing tStart with
  | nil =>
    unfold IsLatticeChain at hchain
    subst hchain
    simp [sumK, sumL, dualChainRHS]
  | cons hd rest ih =>
    rcases hd with ⟨k, l⟩
    rcases hchain with ⟨y, tNext, _hk, _hl, ht, hstep, hrest⟩
    have hih := ih tNext hrest
    have hone := lattice_phase_add_one_eq ht hstep
    unfold sumK sumL dualChainRHS
    have hexp : k + sumK rest + (l + sumL rest) = (k + l) + (sumK rest + sumL rest) := by omega
    rw [hexp, Nat.pow_add, Nat.mul_assoc, hih, Nat.mul_add]
    have hfirst : 2 ^ (k + l) * (3 ^ sumK rest * (tNext + 1)) =
        3 ^ sumK rest * (2 ^ (k + l) * (tNext + 1)) := by
      rw [Nat.mul_left_comm]
    rw [hfirst, hone, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (3 ^ sumK rest) (3 ^ k),
        ← Nat.pow_add, Nat.add_assoc, Nat.mul_assoc]

/-- **Theorem 7.1(b) (Exact Dual Lattice `m`-Cycle Equation):**
For any closed `m`-cycle (`m ≥ 1`) with phases `(k_0, l_0) :: rest` starting at `t_0 = 2^{k_0}(y_0 + 1) - 1`:
1. `3^K < 2^(K + L)` (strict positivity of denominator for any positive cycle), and
2. **`(2^(K + L) - 3^K) * (y_0 + 1) = dualLatticeCycleRHS ((k_0, l_0) :: rest)`**. -/
theorem theorem_7_1_dual_lattice_m_cycle (k0 l0 : Nat) (rest : List (Nat × Nat))
    (y0 : Nat) (hcycle : IsLatticeChain ((k0, l0) :: rest) (latticeVal k0 y0) (latticeVal k0 y0)) :
    let phases := (k0, l0) :: rest
    let K := sumK phases
    let L := sumL phases
    3 ^ K < 2 ^ (K + L) ∧
    (2 ^ (K + L) - 3 ^ K) * (y0 + 1) = dualLatticeCycleRHS phases := by
  have hl0 : 1 ≤ l0 := by
    rcases hcycle with ⟨_, _, _, hl, _, _, _⟩; exact hl
  let phases := (k0, l0) :: rest
  let K := sumK phases
  let L := sumL phases
  have hchain := theorem_7_1_dual_chain_identity phases (latticeVal k0 y0) (latticeVal k0 y0) hcycle
  rw [latticeVal_add_one, dualChainRHS_eq_mul_pow_k0] at hchain
  have hfactor : 2 ^ k0 * (2 ^ (K + L) * (y0 + 1)) =
      2 ^ k0 * (3 ^ K * (y0 + 1) + dualLatticeCycleRHS phases) := by
    calc 2 ^ k0 * (2 ^ (K + L) * (y0 + 1))
        = 2 ^ (K + L) * (2 ^ k0 * (y0 + 1)) := Nat.mul_left_comm _ _ _
      _ = 3 ^ K * (2 ^ k0 * (y0 + 1)) + 2 ^ k0 * dualLatticeCycleRHS phases := hchain
      _ = 2 ^ k0 * (3 ^ K * (y0 + 1)) + 2 ^ k0 * dualLatticeCycleRHS phases := by
          rw [Nat.mul_left_comm]
      _ = 2 ^ k0 * (3 ^ K * (y0 + 1) + dualLatticeCycleRHS phases) := (Nat.mul_add _ _ _).symm
  have hcancel : 2 ^ (K + L) * (y0 + 1) = 3 ^ K * (y0 + 1) + dualLatticeCycleRHS phases :=
    Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k0) hfactor
  have hrhs_pos : 0 < dualLatticeCycleRHS phases := by
    show 0 < 3 ^ sumK rest * (2 ^ l0 - 1) + 2 ^ l0 * dualChainRHS rest
    have h2l : 2 ≤ 2 ^ l0 := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ l0 := Nat.pow_le_pow_right (by omega) hl0
    have hpos3 := pow_three_pos (sumK rest)
    have hprod : 1 ≤ 3 ^ sumK rest * (2 ^ l0 - 1) := Nat.mul_pos hpos3 (by omega)
    omega
  have hlt : 3 ^ K < 2 ^ (K + L) := by
    by_cases hge : 2 ^ (K + L) ≤ 3 ^ K
    · have hmul : 2 ^ (K + L) * (y0 + 1) ≤ 3 ^ K * (y0 + 1) := Nat.mul_le_mul_right _ hge
      omega
    · omega
  refine ⟨hlt, ?_⟩
  have hsub : 2 ^ (K + L) * (y0 + 1) - 3 ^ K * (y0 + 1) = dualLatticeCycleRHS phases := by
    rw [hcancel, Nat.add_sub_cancel_left]
  rw [Nat.sub_mul]
  exact hsub

/-- Specialization of Theorem 7.1 to `m = 1`:
`(2^(k + l) - 3^k) * (y + 1) = 2^l - 1`. -/
theorem theorem_7_1_1cycle_eq {k l y : Nat}
    (hcycle : IsLatticeChain [(k, l)] (latticeVal k y) (latticeVal k y)) :
    3 ^ k < 2 ^ (k + l) ∧ (2 ^ (k + l) - 3 ^ k) * (y + 1) = 2 ^ l - 1 := by
  have h := theorem_7_1_dual_lattice_m_cycle k l [] y hcycle
  simpa [sumK, sumL, dualLatticeCycleRHS, dualChainRHS] using h

/-- Specialization of Theorem 7.1 to `m = 2`:
`(2^(k0 + k1 + l0 + l1) - 3^(k0 + k1)) * (y0 + 1) = 3^k1 * (2^l0 - 1) + 2^(l0 + k1) * (2^l1 - 1)`. -/
theorem theorem_7_1_2cycle_eq {k0 l0 k1 l1 y0 : Nat}
    (hcycle : IsLatticeChain [(k0, l0), (k1, l1)] (latticeVal k0 y0) (latticeVal k0 y0)) :
    3 ^ (k0 + k1) < 2 ^ (k0 + k1 + (l0 + l1)) ∧
    (2 ^ (k0 + k1 + (l0 + l1)) - 3 ^ (k0 + k1)) * (y0 + 1) =
      3 ^ k1 * (2 ^ l0 - 1) + 2 ^ (l0 + k1) * (2 ^ l1 - 1) := by
  have h := theorem_7_1_dual_lattice_m_cycle k0 l0 [(k1, l1)] y0 hcycle
  simpa [sumK, sumL, dualLatticeCycleRHS, dualChainRHS, Nat.pow_add, Nat.mul_assoc] using h

/-! ## Section 2: Unconditional Baker-Free Cycle Exclusions (Multiples of 3 & Repunits) -/

/-- **Theorem 7.2(a) (No Multiple of 3 on ANY Collatz Cycle):**
No odd positive integer divisible by `3` can lie on ANY periodic orbit of `collatzOdd`.
In particular, no even repunit `2^(2j) - 1` lies on ANY cycle of ANY length. -/
theorem collatzOdd_not_dvd_three (x : Nat) : collatzOdd x % 3 ≠ 0 := by
  intro h0
  have hmul := pow_v2_mul_collatzOdd x
  have hdvd : 3 ∣ 2 ^ v2 (3 * x + 1) * collatzOdd x :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h0) _
  rw [hmul] at hdvd
  rcases hdvd with ⟨q, hq⟩
  omega

theorem theorem_7_2_no_multiple_of_three_on_cycle {x m : Nat} (hm : 1 ≤ m)
    (hcyc : iter collatzOdd m x = x) : x % 3 ≠ 0 := by
  have hm' : m = (m - 1) + 1 := by omega
  have hstep : iter collatzOdd m x = collatzOdd (iter collatzOdd (m - 1) x) := by
    conv => lhs; arg 2; rw [hm']
    exact iter_succ_right collatzOdd (m - 1) x
  rw [hstep] at hcyc
  rw [← hcyc]
  exact collatzOdd_not_dvd_three _

theorem theorem_7_2_no_even_repunit_on_cycle {k m : Nat} (hev : k % 2 = 0) (hm : 1 ≤ m) :
    iter collatzOdd m (2 ^ k - 1) ≠ 2 ^ k - 1 := by
  intro hcyc
  have hne := theorem_7_2_no_multiple_of_three_on_cycle hm hcyc
  have hk : k = 2 * (k / 2) := by omega
  have hdvd : (2 ^ k - 1) % 3 = 0 := by rw [hk]; exact pow_four_sub_one_mod3 (k / 2)
  exact hne hdvd

/-- **Theorem 7.2(b) (Phase-Start Rigidity & Post-Decay Lock for Odd Repunits):**
For every odd `k ≥ 3`:
1. No preimage of `2^k - 1` has `v2(3x + 1) = 1` (so `2^k - 1` can NEVER occur mid-countdown).
2. Starting at `t_0 = 2^k - 1`: `l_0 = 1`, `t_1 = P(2^k - 1) = (3^k - 1) / 2`,
   **`rk(t_1) = 1` ALWAYS**, and `P(t_1) = oddPart(3^(k + 1) - 1)`. -/
theorem theorem_7_2_repunit_no_v2_eq_one (k x : Nat) :
    3 * x + 1 ≠ (2 ^ k - 1) * 2 := by
  have hmod : ∀ n, (2 ^ n) % 3 = 1 ∨ (2 ^ n) % 3 = 2 := by
    intro n
    induction n with
    | zero => left; decide
    | succ n ih => rw [Nat.pow_succ]; rcases ih with h | h <;> omega
  have h2k : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [Nat.pow_succ]
  have hpos := Nat.two_pow_pos k
  have hval : (2 ^ k - 1) * 2 = 2 ^ (k + 1) - 2 := by
    rw [Nat.sub_mul, Nat.one_mul, h2k]
  rw [hval]
  have h2k1 := hmod (k + 1)
  have hge2 : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rcases h2k1 with h | h <;> omega

theorem theorem_7_2_odd_repunit_next_two_phases {k : Nat} (hk : 3 ≤ k) (hodd : k % 2 = 1) :
    latticePhaseHalvings (2 ^ k - 1) = 1 ∧
    latticePhase (2 ^ k - 1) = (3 ^ k - 1) / 2 ∧
    rk (latticePhase (2 ^ k - 1)) = 1 ∧
    latticePhase (latticePhase (2 ^ k - 1)) = oddPart (3 ^ (k + 1) - 1) := by
  have hrk0 : rk (2 ^ k - 1) = k := by
    unfold rk
    have hpos := Nat.two_pow_pos k
    have : 2 ^ k - 1 + 1 = 2 ^ k := by omega
    rw [this, v2_pow_two]
  have hy0 : (2 ^ k - 1 + 1) / 2 ^ k - 1 = 0 := by
    have hpos := Nat.two_pow_pos k
    have : 2 ^ k - 1 + 1 = 2 ^ k := by omega
    rw [this, Nat.div_self hpos]
  have hcol0 : latticeCollapse k 0 = 3 ^ k - 1 := by simp [latticeCollapse]
  have hv0 : v2 (3 ^ k - 1) = 1 := v2_three_pow_odd_sub_one hodd
  have hl0 : latticePhaseHalvings (2 ^ k - 1) = 1 := by
    show v2 (latticeCollapse (rk (2 ^ k - 1)) ((2 ^ k - 1 + 1) / 2 ^ rk (2 ^ k - 1) - 1)) = 1
    rw [hrk0, hy0, hcol0, hv0]
  have ht1 : latticePhase (2 ^ k - 1) = (3 ^ k - 1) / 2 := by
    show oddPart (latticeCollapse (rk (2 ^ k - 1)) ((2 ^ k - 1 + 1) / 2 ^ rk (2 ^ k - 1) - 1)) = _
    rw [hrk0, hy0, hcol0]
    unfold oddPart; rw [hv0]
  have hge3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by simp
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hmod4 := pow_three_mod4_odd hodd
  have hmod8 := pow_three_mod8_odd hodd
  have hrk1 : rk ((3 ^ k - 1) / 2) = 1 := by
    unfold rk
    have hadd1 : (3 ^ k - 1) / 2 + 1 = (3 ^ k + 1) / 2 := by omega
    rw [hadd1]
    have h2eq : (3 ^ k + 1) / 2 = 2 ^ 1 * ((3 ^ k + 1) / 4) := by omega
    have hodd_q : ((3 ^ k + 1) / 4) % 2 = 1 := by omega
    exact (v2_unique h2eq hodd_q).1
  have ht2 : latticePhase ((3 ^ k - 1) / 2) = oddPart (3 ^ (k + 1) - 1) := by
    show oddPart (latticeCollapse (rk ((3 ^ k - 1) / 2))
      (((3 ^ k - 1) / 2 + 1) / 2 ^ rk ((3 ^ k - 1) / 2) - 1)) = _
    rw [hrk1]
    have hy1_add : ((3 ^ k - 1) / 2 + 1) / 2 ^ 1 - 1 + 1 = (3 ^ k + 1) / 4 := by
      simp only [Nat.pow_one]
      omega
    unfold latticeCollapse
    rw [hy1_add]
    have h3k1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hH1 : 3 ^ 1 * ((3 ^ k + 1) / 4) - 1 = (3 ^ (k + 1) - 1) / 4 := by omega
    rw [hH1]
    have hge27 : 27 ≤ 3 ^ (k + 1) := by
      calc 27 = 3 ^ 3 := by decide
        _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4dvd : (3 ^ (k + 1) - 1) % 4 = 0 := by
      have : k + 1 = 2 * ((k + 1) / 2) := by omega
      have h1 := pow_three_mod4_even ((k + 1) / 2)
      rw [← this] at h1
      omega
    have hq_pos : 0 < (3 ^ (k + 1) - 1) / 4 := by omega
    have h4eq : 3 ^ (k + 1) - 1 = 4 * ((3 ^ (k + 1) - 1) / 4) := by omega
    conv => rhs; rw [h4eq]
    rw [oddPart_mul (by decide) hq_pos]
    have ho4 : oddPart 4 = 1 :=
      (v2_unique (n := 4) (k := 2) (m := 1) (by decide) (by decide)).2
    rw [ho4, Nat.one_mul]
  refine ⟨hl0, ht1, ?_, ?_⟩
  · rw [ht1]; exact hrk1
  · rw [ht1]; exact ht2

/-- Growth lemma: for `k ≥ 10`, `4 * k * 2^k < 3^k`. -/
theorem four_k_pow2_lt_pow3 {k : Nat} (hk : 10 ≤ k) : 4 * k * 2 ^ k < 3 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hbase : k < 10
    · have hk10 : k + 1 = 10 := by omega
      rw [hk10]; decide
    · have ih' := ih (by omega)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ]; omega
      have hstep : 4 * (k + 1) * 2 ^ (k + 1) ≤ 3 * (4 * k * 2 ^ k) := by
        rw [h2]
        have hfactor : 4 * (k + 1) * (2 * 2 ^ k) = (8 * k + 8) * 2 ^ k := by
          calc 4 * (k + 1) * (2 * 2 ^ k)
              = (4 * (k + 1) * 2) * 2 ^ k := (Nat.mul_assoc _ _ _).symm
            _ = (8 * k + 8) * 2 ^ k := by congr 1; omega
        have hfactor2 : 3 * (4 * k * 2 ^ k) = (12 * k) * 2 ^ k := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        rw [hfactor, hfactor2]
        exact Nat.mul_le_mul_right (2 ^ k) (by omega)
      have h3ih : 3 * (4 * k * 2 ^ k) < 3 * 3 ^ k := Nat.mul_lt_mul_of_pos_left ih' (by decide)
      rw [h3]; exact Nat.lt_of_le_of_lt hstep h3ih

/-- Growth lemma for 2-cycles: for `k ≥ 7`, `4 * (k + 1) * 2^k < 3^(k + 1)`. -/
theorem four_k1_pow2_lt_pow3_succ {k : Nat} (hk : 7 ≤ k) :
    4 * (k + 1) * 2 ^ k < 3 ^ (k + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hbase : k < 7
    · have hk7 : k + 1 = 7 := by omega
      rw [hk7]; decide
    · have ih' := ih (by omega)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have h3 : 3 ^ (k + 1 + 1) = 3 * 3 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      have hstep : 4 * (k + 1 + 1) * 2 ^ (k + 1) ≤ 3 * (4 * (k + 1) * 2 ^ k) := by
        rw [h2]
        have hfactor : 4 * (k + 1 + 1) * (2 * 2 ^ k) = (8 * k + 16) * 2 ^ k := by
          calc 4 * (k + 1 + 1) * (2 * 2 ^ k)
              = (4 * (k + 1 + 1) * 2) * 2 ^ k := (Nat.mul_assoc _ _ _).symm
            _ = (8 * k + 16) * 2 ^ k := by congr 1; omega
        have hfactor2 : 3 * (4 * (k + 1) * 2 ^ k) = (12 * k + 12) * 2 ^ k := by
          calc 3 * (4 * (k + 1) * 2 ^ k)
              = (3 * (4 * (k + 1))) * 2 ^ k := (Nat.mul_assoc _ _ _).symm
            _ = (12 * k + 12) * 2 ^ k := by congr 1; omega
        rw [hfactor, hfactor2]
        exact Nat.mul_le_mul_right (2 ^ k) (by omega)
      have h3ih : 3 * (4 * (k + 1) * 2 ^ k) < 3 * 3 ^ (k + 1) :=
        Nat.mul_lt_mul_of_pos_left ih' (by decide)
      rw [h3]; exact Nat.lt_of_le_of_lt hstep h3ih

/-- Helper: `2 ^ v2 n ≤ n` for all `n ≥ 1`. -/
theorem pow_v2_le {n : Nat} (hn : 1 ≤ n) : 2 ^ v2 n ≤ n := by
  have hmul := pow_v2_mul_oddPart n
  have hpos := oddPart_pos (by omega : 0 < n)
  calc 2 ^ v2 n ≤ 2 ^ v2 n * oddPart n := Nat.le_mul_of_pos_right _ hpos
    _ = n := hmul

/-- **Theorem 7.2(c) (Unconditional Baker-Free Exclusion of ALL Repunit 1-Cycles):**
For EVERY `k ≥ 2`, `2^k - 1` cannot be a 1-cycle: `latticePhase (2^k - 1) ≠ 2^k - 1`. -/
theorem theorem_7_2_no_repunit_1cycle {k : Nat} (hk : 2 ≤ k) :
    latticePhase (2 ^ k - 1) ≠ 2 ^ k - 1 := by
  intro heq
  have hrk0 : rk (2 ^ k - 1) = k := by
    unfold rk
    have hpos := Nat.two_pow_pos k
    have : 2 ^ k - 1 + 1 = 2 ^ k := by omega
    rw [this, v2_pow_two]
  have hy0 : (2 ^ k - 1 + 1) / 2 ^ k - 1 = 0 := by
    have hpos := Nat.two_pow_pos k
    have : 2 ^ k - 1 + 1 = 2 ^ k := by omega
    rw [this, Nat.div_self hpos]
  have hlp : latticePhase (2 ^ k - 1) = oddPart (3 ^ k - 1) := by
    show oddPart (latticeCollapse (rk (2 ^ k - 1)) ((2 ^ k - 1 + 1) / 2 ^ rk (2 ^ k - 1) - 1)) = _
    rw [hrk0, hy0]; simp [latticeCollapse]
  rw [hlp] at heq
  have hmul : 2 ^ v2 (3 ^ k - 1) * (2 ^ k - 1) = 3 ^ k - 1 := by
    rw [← heq]; exact pow_v2_mul_oddPart (3 ^ k - 1)
  by_cases hodd : k % 2 = 1
  · have hv := v2_three_pow_odd_sub_one hodd
    rw [hv] at hmul
    have hk3 : 3 ≤ k := by omega
    have hgt : ∀ m, 3 ≤ m → 2 ^ (m + 1) < 3 ^ m := by
      intro m
      induction m with
      | zero => omega
      | succ m ih =>
        intro hm
        by_cases hbase : m < 3
        · have hm3 : m + 1 = 3 := by omega
          rw [hm3]; decide
        · have ih' := ih (by omega)
          have h2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
          have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ]; omega
          omega
    have hgt_k := hgt k hk3
    have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpos := Nat.two_pow_pos k
    omega
  · have hev : k % 2 = 0 := by omega
    have hv := v2_three_pow_even_k hk hev
    rw [hv] at hmul
    by_cases hsmall : k < 10
    · have hcases : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · have : v2 2 = 1 := (v2_unique (n := 2) (k := 1) (m := 1) (by decide) (by decide)).1
        rw [this] at hmul; omega
      · have : v2 4 = 2 := (v2_unique (n := 4) (k := 2) (m := 1) (by decide) (by decide)).1
        rw [this] at hmul; omega
      · have : v2 6 = 1 := (v2_unique (n := 6) (k := 1) (m := 3) (by decide) (by decide)).1
        rw [this] at hmul; omega
      · have : v2 8 = 3 := (v2_unique (n := 8) (k := 3) (m := 1) (by decide) (by decide)).1
        rw [this] at hmul; omega
    · have hk10 : 10 ≤ k := by omega
      have hle_v : 2 ^ (v2 k + 2) ≤ 4 * k := by
        rw [Nat.pow_add]
        have := pow_v2_le (n := k) (by omega)
        omega
      have hlt_prod : 2 ^ (v2 k + 2) * (2 ^ k - 1) < 4 * k * 2 ^ k := by
        have h1 : 2 ^ (v2 k + 2) * (2 ^ k - 1) ≤ (4 * k) * (2 ^ k - 1) :=
          Nat.mul_le_mul_right _ hle_v
        have hpos2 := Nat.two_pow_pos k
        have h2 : (4 * k) * (2 ^ k - 1) < (4 * k) * 2 ^ k :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      have hbig := four_k_pow2_lt_pow3 hk10
      omega

/-- **Theorem 7.2(d) (Unconditional Baker-Free Exclusion of ALL Repunit 2-Cycles):**
For EVERY `k ≥ 2`, `2^k - 1` cannot lie on ANY 2-cycle:
`latticePhase (latticePhase (2^k - 1)) ≠ 2^k - 1`. -/
theorem theorem_7_2_no_repunit_2cycle {k : Nat} (hk : 2 ≤ k) :
    latticePhase (latticePhase (2 ^ k - 1)) ≠ 2 ^ k - 1 := by
  intro heq
  by_cases hev : k % 2 = 0
  · have h2k_odd : (2 ^ k - 1) % 2 = 1 := by
      have : 2 ^ k % 2 = 0 := by
        have : k = (k - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      have := Nat.two_pow_pos k; omega
    have ht1_odd : latticePhase (2 ^ k - 1) % 2 = 1 := latticePhase_odd h2k_odd
    have hnot3 := (theorem_6_1_lattice_phase_laws ht1_odd).2.2.2
    rw [heq] at hnot3
    have hk' : k = 2 * (k / 2) := by omega
    have hdvd : (2 ^ k - 1) % 3 = 0 := by rw [hk']; exact pow_four_sub_one_mod3 (k / 2)
    exact hnot3 hdvd
  · have hodd : k % 2 = 1 := by omega
    have hk3 : 3 ≤ k := by omega
    have ht2 := (theorem_7_2_odd_repunit_next_two_phases hk3 hodd).2.2.2
    rw [ht2] at heq
    have hmul : 2 ^ v2 (3 ^ (k + 1) - 1) * (2 ^ k - 1) = 3 ^ (k + 1) - 1 := by
      rw [← heq]; exact pow_v2_mul_oddPart (3 ^ (k + 1) - 1)
    have hv := v2_three_pow_even_k (k := k + 1) (by omega) (by omega)
    rw [hv] at hmul
    by_cases hsmall : k < 7
    · have hcases : k = 3 ∨ k = 5 := by omega
      rcases hcases with rfl | rfl
      · have : v2 4 = 2 := (v2_unique (n := 4) (k := 2) (m := 1) (by decide) (by decide)).1
        rw [this] at hmul; omega
      · have : v2 6 = 1 := (v2_unique (n := 6) (k := 1) (m := 3) (by decide) (by decide)).1
        rw [this] at hmul; omega
    · have hk7 : 7 ≤ k := by omega
      have hle_v : 2 ^ (v2 (k + 1) + 2) ≤ 4 * (k + 1) := by
        rw [Nat.pow_add]
        have := pow_v2_le (n := k + 1) (by omega)
        omega
      have hlt_prod : 2 ^ (v2 (k + 1) + 2) * (2 ^ k - 1) < 4 * (k + 1) * 2 ^ k := by
        have h1 : 2 ^ (v2 (k + 1) + 2) * (2 ^ k - 1) ≤ (4 * (k + 1)) * (2 ^ k - 1) :=
          Nat.mul_le_mul_right _ hle_v
        have hpos2 := Nat.two_pow_pos k
        have h2 : (4 * (k + 1)) * (2 ^ k - 1) < (4 * (k + 1)) * 2 ^ k :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      have hbig := four_k1_pow2_lt_pow3_succ hk7
      omega

/-! ## Section 3: Unconditional Pure-`Nat` Exclusion of ALL 1-Cycles up to `k ≤ 15600` -/

/-- Pure-`Nat` Bernoulli lemma: `(M + 1)^(n + 1) ≤ (M + 1) * M^n + n * (M + 1)^n`. -/
theorem nat_bernoulli_step (M n : Nat) :
    (M + 1) ^ (n + 1) ≤ (M + 1) * M ^ n + n * (M + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (M + 1) ^ (n + 2) = M * (M + 1) ^ (n + 1) + (M + 1) ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm _ M]
    have h2 : M * (M + 1) ^ (n + 1) ≤ M * ((M + 1) * M ^ n + n * (M + 1) ^ n) :=
      Nat.mul_le_mul_left M ih
    have ha : M * ((M + 1) * M ^ n) = (M + 1) * M ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (M ^ n) M, Nat.mul_left_comm]
    have hb : M * (n * (M + 1) ^ n) ≤ n * (M + 1) ^ (n + 1) := by
      rw [Nat.mul_left_comm, Nat.pow_succ]
      have hle : M * (M + 1) ^ n ≤ (M + 1) ^ n * (M + 1) := by
        rw [Nat.mul_comm ((M + 1) ^ n)]; exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.mul_le_mul_left n hle
    have hc : (n + 1) * (M + 1) ^ (n + 1) = n * (M + 1) ^ (n + 1) + (M + 1) ^ (n + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [h1, hc]
    rw [Nat.mul_add, ha] at h2
    omega

/-- Pure-`Nat` strict Bernoulli doubling bound:
if `2 * n < M + 1`, then `(M + 1)^n < 2 * M^n`. -/
theorem nat_bernoulli_double {M n : Nat} (hn : 2 * n < M + 1) :
    (M + 1) ^ n < 2 * M ^ n := by
  have hb := nat_bernoulli_step M n
  have h2b : 2 * (M + 1) ^ (n + 1) ≤ (M + 1) * (2 * M ^ n) + (2 * n) * (M + 1) ^ n := by
    have h := Nat.mul_le_mul_left 2 hb
    rw [Nat.mul_add, Nat.mul_left_comm 2 (M + 1), ← Nat.mul_assoc 2 n] at h
    exact h
  have hpos_pow : 0 < (M + 1) ^ n := Nat.pow_pos (by omega)
  have hstrict : (2 * n) * (M + 1) ^ n < (M + 1) * (M + 1) ^ n :=
    Nat.mul_lt_mul_of_pos_right hn hpos_pow
  have hpow_succ : (M + 1) * (M + 1) ^ n = (M + 1) ^ (n + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow_succ] at hstrict
  have hmul : (M + 1) * (M + 1) ^ n < (M + 1) * (2 * M ^ n) := by
    rw [hpow_succ]; omega
  exact Nat.lt_of_mul_lt_mul_left hmul

set_option exponentiation.threshold 60000 in
/-- Kernel-verified exact upper convergent of `log_2(3)`: `p_9/q_9 = 24727/15601` (`3^15601 < 2^24727`). -/
theorem convergent_upper_p9_q9 : 3 ^ 15601 < 2 ^ 24727 := by decide

set_option exponentiation.threshold 60000 in
/-- Kernel-verified exact lower convergent of `log_2(3)`: `p_10/q_10 = 50508/31867` (`2^50508 < 3^31867`). -/
theorem convergent_lower_p10_q10 : 2 ^ 50508 < 3 ^ 31867 := by decide

/-- Exhaustive pure-`Nat` check for small `2 ≤ k ≤ 29` and `1 ≤ l ≤ 25` (for `k ≤ 29`,
`3^29 < 2^46`, so any `l ≥ 20` has `2^(k + l) ≥ 2 * 3^k` automatically!). -/
def checkSmall1CyclePair (k l : Nat) : Bool :=
  if 3 ^ k < 2 ^ (k + l) then decide (2 ^ l ≤ 2 ^ (k + l) - 3 ^ k) else true

theorem checkSmall1Cycle_all :
    (List.range 28).all (fun i =>
      (List.range 48).all (fun l => checkSmall1CyclePair (i + 2) l)) = true := by decide

/-- **Theorem 7.3(a) (Small-Range 1-Cycle Exclusion `2 ≤ k ≤ 29`):** -/
theorem no_1cycle_ineq_small {k l : Nat} (hk2 : 2 ≤ k) (hk29 : k ≤ 29)
    (hlt : 3 ^ k < 2 ^ (k + l)) : 2 ^ l ≤ 2 ^ (k + l) - 3 ^ k := by
  by_cases hl_small : l < 48
  · have hall := checkSmall1Cycle_all
    have hmem_k : k - 2 ∈ List.range 28 := List.mem_range.mpr (by omega)
    have hmem_l : l ∈ List.range 48 := List.mem_range.mpr hl_small
    have hok1 := List.all_eq_true.mp hall (k - 2) hmem_k
    have hok2 := List.all_eq_true.mp hok1 l hmem_l
    have hkeq : (k - 2) + 2 = k := by omega
    rw [hkeq] at hok2
    unfold checkSmall1CyclePair at hok2
    simp only [hlt, ↓reduceIte] at hok2
    exact of_decide_eq_true hok2
  · -- For l ≥ 48 and k ≤ 29: 3^k ≤ 3^29 < 2^46 ≤ 2^l, and 2^(k + l) ≥ 4 * 2^l, so 2^(k+l) - 3^k ≥ 3 * 2^l ≥ 2^l!
    have h3_bound : 3 ^ k ≤ 3 ^ 29 := Nat.pow_le_pow_right (by omega) hk29
    have h3_lt_2_48 : 3 ^ 29 < 2 ^ 48 := by decide
    have h2_48_le : 2 ^ 48 ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) (by omega)
    have h2k_ge4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
    have h2kl : 4 * 2 ^ l ≤ 2 ^ (k + l) := by
      rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h2k_ge4
    omega

set_option exponentiation.threshold 60000 in
/-- **Theorem 7.3(b) (Convergent-Determinant + Bernoulli Exclusion for `30 ≤ k ≤ 15600`):**
Pure-`Nat` certificate proving NO `k ∈ [30, 15600]` admits `l ≥ 1` with
`3^k < 2^(k + l)` and `2^(k + l) - 3^k < 2^l`. -/
theorem no_1cycle_ineq_mid {k l : Nat} (hk30 : 30 ≤ k) (hk15600 : k ≤ 15600)
    (hlt : 3 ^ k < 2 ^ (k + l)) : 2 ^ l ≤ 2 ^ (k + l) - 3 ^ k := by
  by_cases hgood : 2 ^ l ≤ 2 ^ (k + l) - 3 ^ k
  · exact hgood
  · exfalso
    have hgap : 2 ^ (k + l) - 3 ^ k < 2 ^ l := by omega
    -- Step 1: 2^50508 < 3^31867 and 3^k < 2^(k + l) imply 50508 * k < 31867 * (k + l)
    have hk_pos : 0 < k := Nat.lt_of_lt_of_le (by decide : 0 < 30) hk30
    have hpow1 : 2 ^ (50508 * k) < 2 ^ (31867 * (k + l)) := by
      calc 2 ^ (50508 * k) = (2 ^ 50508) ^ k := Nat.pow_mul 2 50508 k
        _ < (3 ^ 31867) ^ k := pow_strict_mono hk_pos convergent_lower_p10_q10
        _ = (3 ^ k) ^ 31867 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        _ < (2 ^ (k + l)) ^ 31867 := pow_strict_mono (Nat.zero_lt_succ 31866) hlt
        _ = 2 ^ (31867 * (k + l)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hlin1 : 50508 * k < 31867 * (k + l) := by
      by_cases hle : 31867 * (k + l) ≤ 50508 * k
      · have := Nat.pow_le_pow_right (n := 2) (by omega) hle
        omega
      · omega
    -- Step 2: Multiply by q9 = 15601 and use determinant 24727 * 31867 - 50508 * 15601 = 1!
    let n : Nat := 15601 * 31867
    have hlin2 : 24727 * 31867 * k + 1 ≤ n * (k + l) := by
      show 24727 * 31867 * k + 1 ≤ 15601 * 31867 * (k + l)
      omega
    -- Step 3: Using 3^15601 < 2^24727, deduce 2 * 3^(n * k) < 2^(n * (k + l))
    have hupper : 2 * 3 ^ (n * k) < 2 ^ (n * (k + l)) := by
      have h3_lt : 3 ^ (n * k) < 2 ^ (24727 * 31867 * k) := by
        calc 3 ^ (n * k) = (3 ^ 15601) ^ (31867 * k) := by
              rw [← Nat.pow_mul]; congr 1
              show 15601 * 31867 * k = 15601 * (31867 * k)
              rw [Nat.mul_assoc]
          _ < (2 ^ 24727) ^ (31867 * k) := pow_strict_mono (by omega) convergent_upper_p9_q9
          _ = 2 ^ (24727 * 31867 * k) := by rw [← Nat.pow_mul, Nat.mul_assoc]
      have h2_le : 2 * 2 ^ (24727 * 31867 * k) ≤ 2 ^ (n * (k + l)) := by
        calc 2 * 2 ^ (24727 * 31867 * k)
            = 2 ^ (24727 * 31867 * k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ (n * (k + l)) := Nat.pow_le_pow_right (by omega) hlin2
      omega
    -- Step 4: From 2^(k + l) - 3^k < 2^l, we have 2^(k + l) * (2^k - 1) < 2^k * 3^k
    have hbase : 2 ^ (k + l) * (2 ^ k - 1) < 2 ^ k * 3 ^ k := by
      have h2s : 2 ^ (k + l) = 2 ^ k * 2 ^ l := Nat.pow_add 2 k l
      have hmul : 2 ^ (k + l) * (2 ^ k - 1) = 2 ^ k * (2 ^ (k + l) - 2 ^ l) := by
        rw [Nat.mul_sub, Nat.mul_one, Nat.mul_sub, ← h2s, Nat.mul_comm (2 ^ (k + l)) (2 ^ k)]
      have hsub_lt : 2 ^ (k + l) - 2 ^ l < 3 ^ k := by
        have h2l_le : 2 ^ l ≤ 2 ^ (k + l) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [hmul]
      exact Nat.mul_lt_mul_of_pos_left hsub_lt (Nat.two_pow_pos k)
    have hbase_pow : 2 ^ (n * (k + l)) * (2 ^ k - 1) ^ n < (2 ^ k) ^ n * 3 ^ (n * k) := by
      have hp := pow_strict_mono (m := n) (by decide) hbase
      rw [Nat.mul_pow, Nat.mul_pow] at hp
      have h1 : (2 ^ (k + l)) ^ n = 2 ^ (n * (k + l)) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have h2 : (3 ^ k) ^ n = 3 ^ (n * k) := by rw [← Nat.pow_mul, Nat.mul_comm]
      rw [h1, h2] at hp
      exact hp
    -- Step 5: Bernoulli doubling bound: since k ≥ 30, 2 * n < 2^k, so (2^k)^n < 2 * (2^k - 1)^n!
    have h2k_ge : 2 ^ 30 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk30
    have h2n_lt : 2 * n < (2 ^ k - 1) + 1 := by
      have h30 : 2 * (15601 * 31867) < 2 ^ 30 := by decide
      have hpos2 := Nat.two_pow_pos k
      omega
    have hbern : (2 ^ k) ^ n < 2 * (2 ^ k - 1) ^ n := by
      have h := nat_bernoulli_double (M := 2 ^ k - 1) (n := n) h2n_lt
      have hpos2 := Nat.two_pow_pos k
      have heq : 2 ^ k - 1 + 1 = 2 ^ k := by omega
      rw [heq] at h
      exact h
    -- Step 6: Combine Steps 3, 4, 5 for contradiction!
    have hcontra : 2 ^ (n * (k + l)) * (2 ^ k - 1) ^ n < 2 ^ (n * (k + l)) * (2 ^ k - 1) ^ n := by
      calc 2 ^ (n * (k + l)) * (2 ^ k - 1) ^ n
          < (2 ^ k) ^ n * 3 ^ (n * k) := hbase_pow
        _ < (2 * (2 ^ k - 1) ^ n) * 3 ^ (n * k) :=
            Nat.mul_lt_mul_of_pos_right hbern (pow_three_pos _)
        _ = (2 ^ k - 1) ^ n * (2 * 3 ^ (n * k)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm]
        _ < (2 ^ k - 1) ^ n * 2 ^ (n * (k + l)) :=
            Nat.mul_lt_mul_of_pos_left hupper (Nat.pow_pos (by have := Nat.two_pow_pos k; omega))
        _ = 2 ^ (n * (k + l)) * (2 ^ k - 1) ^ n := Nat.mul_comm _ _
    exact Nat.lt_irrefl _ hcontra

/-- **Theorem 7.3 (Unconditional Exclusion of ALL Collatz 1-Cycles for `2 ≤ k ≤ 15600`):**
For every `k, l, y` with `2 ≤ k ≤ 15600` and `1 ≤ l`, no 1-cycle exists! -/
theorem theorem_7_3_no_1cycle_up_to_15600 {k l y : Nat} (hk2 : 2 ≤ k) (hk15600 : k ≤ 15600) :
    ¬ IsLatticeChain [(k, l)] (latticeVal k y) (latticeVal k y) := by
  intro hcyc
  rcases theorem_7_1_1cycle_eq hcyc with ⟨hlt, heq⟩
  have hge : 2 ^ l ≤ 2 ^ (k + l) - 3 ^ k := by
    by_cases h29 : k ≤ 29
    · exact no_1cycle_ineq_small hk2 h29 hlt
    · exact no_1cycle_ineq_mid (by omega) hk15600 hlt
  have hmul : 2 ^ l ≤ (2 ^ (k + l) - 3 ^ k) * (y + 1) :=
    Nat.le_trans hge (Nat.le_mul_of_pos_right _ (by omega))
  have hpos := Nat.two_pow_pos l
  omega

/-! ## Section 4: Steiner's (1977) Global 1-Cycle Theorem via Laurent–Mignotte–Nesterenko (1995) -/

/-- Exact integer form of Laurent–Mignotte–Nesterenko (1995) Corollary 2 for `k > 15600`:
for all `k > 15600` and `s` with `3^k < 2^s`, `(2^s - 3^k) * 2^(k - 1) ≥ 3^k`
(equivalent to `2^s / 3^k - 1 ≥ 2^{-(k - 1)}`, implied immediately by
`s ln 2 - k ln 3 ≥ exp(-24.34 * max(ln(s/ln 3 + k/ln 2) + 0.14, 21)^2 * ln 2 * ln 3)`
since `(k - 1) ln 2 > 10813 > 8174` at `k = 15601` and grows linearly vs `(ln k)^2`). -/
def LMN1995_LinearFormBound : Prop :=
  ∀ k s : Nat, 15600 < k → 3 ^ k < 2 ^ s → 3 ^ k ≤ (2 ^ s - 3 ^ k) * 2 ^ (k - 1)

/-- **Theorem 7.4 (Steiner's 1977 Global 1-Cycle Theorem):**
Given the Laurent–Mignotte–Nesterenko (1995) linear-form-in-logarithms lower bound for
`k > 15600`, **NO non-trivial Collatz 1-cycle exists for ANY `k ≥ 2`** (nor for `k = 1, y ≥ 1`):
the ONLY Collatz 1-cycle in `ℕ⁺` is the trivial fixed point `t = 1` (`k = 1, l = 1, y = 0`)! -/
theorem theorem_7_4_steiner_global_1cycle (hLMN : LMN1995_LinearFormBound)
    {k l y : Nat} (hcyc : IsLatticeChain [(k, l)] (latticeVal k y) (latticeVal k y)) :
    k = 1 ∧ l = 1 ∧ y = 0 ∧ latticeVal k y = 1 := by
  have hk1 : 1 ≤ k := by rcases hcyc with ⟨_, _, hk, _, _, _, _⟩; exact hk
  have hl1 : 1 ≤ l := by rcases hcyc with ⟨_, _, _, hl, _, _, _⟩; exact hl
  rcases theorem_7_1_1cycle_eq hcyc with ⟨hlt, heq⟩
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    have h2l : 2 ^ (1 + l) = 2 * 2 ^ l := by rw [Nat.add_comm, Nat.pow_succ]; omega
    have hpos := Nat.two_pow_pos l
    have hle : 2 ^ (1 + l) - 3 ≤ 2 ^ l - 1 := by
      calc 2 ^ (1 + l) - 3 ≤ (2 ^ (1 + l) - 3) * (y + 1) := Nat.le_mul_of_pos_right _ (by omega)
        _ = 2 ^ l - 1 := heq
    have h2l_le2 : 2 ^ l ≤ 2 := by omega
    have hl_eq1 : l = 1 := by
      by_cases hl2 : 2 ≤ l
      · have : 4 ≤ 2 ^ l := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) hl2
        omega
      · omega
    subst hl_eq1
    have hy0 : y = 0 := by
      simp at heq; omega
    subst hy0
    exact ⟨rfl, rfl, rfl, by decide⟩
  · exfalso
    have hk2 : 2 ≤ k := by omega
    by_cases h15600 : k ≤ 15600
    · exact theorem_7_3_no_1cycle_up_to_15600 hk2 h15600 hcyc
    · have hbig : 15600 < k := by omega
      have hbound := hLMN k (k + l) hbig hlt
      have hgap : 2 ^ (k + l) - 3 ^ k < 2 ^ l := by
        have h1 : 2 ^ (k + l) - 3 ^ k ≤ 2 ^ l - 1 := by
          calc 2 ^ (k + l) - 3 ^ k
              ≤ (2 ^ (k + l) - 3 ^ k) * (y + 1) := Nat.le_mul_of_pos_right _ (by omega)
            _ = 2 ^ l - 1 := heq
        have hpos := Nat.two_pow_pos l
        omega
      have h3_lt : 3 ^ k < 2 ^ l * 2 ^ (k - 1) := by
        have h1 := Nat.mul_lt_mul_of_pos_right hgap (Nat.two_pow_pos (k - 1))
        omega
      have hpow_half : 2 * (2 ^ l * 2 ^ (k - 1)) = 2 ^ (k + l) := by
        rw [Nat.mul_comm (2 ^ l), ← Nat.pow_add, Nat.mul_comm 2, ← Nat.pow_succ]
        congr 1; omega
      have h2l_le_half : 2 ^ l ≤ 2 ^ l * 2 ^ (k - 1) :=
        Nat.le_mul_of_pos_right _ (Nat.two_pow_pos (k - 1))
      omega

/-! ## Section 5: Lattice `m`-Cycle Phase Height Bounds -/

/-- **Theorem 7.5 (Lattice Phase Height & Local-Minimum Growth Bounds):**
For any lattice phase `(k, l)` mapping `t = 2^k(y + 1) - 1` to `tNext`:
1. `2^k ≤ t + 1` (each upward run of length `k` forces `t ≥ 2^k - 1`).
2. `2^(k + l) * tNext < 3^k * (t + 1)` (strict phase upper bound). -/
theorem theorem_7_5_lattice_phase_height {k l y tNext : Nat}
    (hstep : 2 ^ l * tNext = 3 ^ k * (y + 1) - 1) :
    2 ^ k ≤ latticeVal k y + 1 ∧
    2 ^ (k + l) * tNext < 3 ^ k * (latticeVal k y + 1) := by
  rw [latticeVal_add_one]
  refine ⟨Nat.le_mul_of_pos_right _ (by omega), ?_⟩
  rw [Nat.pow_add, Nat.mul_assoc, hstep, Nat.mul_left_comm (3 ^ k)]
  have hpos3 : 1 ≤ 3 ^ k * (y + 1) := Nat.mul_pos (pow_three_pos k) (by omega)
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos k)

end CollatzResearch
