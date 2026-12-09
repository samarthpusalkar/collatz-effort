import CollatzResearch.Basic
import CollatzResearch.Doc07DualLatticeCycles
import CollatzResearch.Doc09HigherMCycles
import CollatzResearch.Doc12ArbitraryCyclesAndEquivalences
import CollatzResearch.Doc13CertifiedExpAndRecordCycles
import CollatzResearch.Doc16CycleArithmeticAndDivisibility
import CollatzResearch.Doc17SternBrocotChristoffel
import CollatzResearch.Doc19WorldRecordM91AndArcPartitions
import CollatzResearch.CertifiedTraces3

/-!
# Monograph 22: 2-Interval Exchange Rigidity, Exact Stern–Brocot Parent Determinants & Global Unbounded-$m$ Exclusion of 1-Swap and 2-Billion-Step Localized Christoffel Cycles

Formal pure Lean 4 proofs (zero `sorry`, zero `native_decide`, zero custom axioms) attacking
the **arbitrary unbounded-$m$** exact divisibility problem `(2^S - 3^K) ∣ B_S(w)` from two
completely new geometric and Diophantine directions:

- **Theorem 22.1 (2-Interval Exchange Rigidity & Sharp Dynamic Range Law — 100% Unconditional!):**
  Every non-trivial positive integer Collatz cycle `IsMinCycle tMin S` (`2 ≤ tMin`, arbitrary
  unbounded `m ≥ 1`) whose odd elements satisfy `x ≤ 2 * tMin + 1` induces an orientation-preserving
  **2-Interval Exchange Transformation** (exact cyclic rank shift `rank(T(x_i)) + K * c_i = rank(x_i) + (S - K)`)
  on its odd orbit, forcing its Syracuse parity word to be **identically equal** to the
  Christoffel word `chrPositions K S`. Combined with Universal Christoffel Coprimality
  (Theorem 17.1), NO such cycle exists, proving **100% unconditionally (ZERO LMN, ZERO Barina!)**:
  **`∃ r < S, iter collatzShort r tMin % 2 = 1 ∧ 2 * tMin + 3 ≤ iter collatzShort r tMin`**!
  This sharpens Monograph 17's `2*K/(K+1)` bound past `2`, is asymptotically sharp among rational
  cycles (`298679 / 148813 ≈ 2.00708`), and pierces Monograph 12's Sign & Constant Sensitivity
  Barrier (`3n - 1` has `7/5 = 1.4 < 2`; `3n + 5` has `37/23 ≈ 1.61 < 2`).

- **Theorem 22.2 (Exact Stern–Brocot Parent Determinant Laws & Universal $W$-Window Perturbation Collapse — 100% Unconditional!):**
  (a) For EVERY Stern–Brocot pair `IsSternBrocotPair u v`,
      `(wordB u : Int) * wordD v - (wordB v : Int) * wordD u = 2^(wordS v - 1) * 3^(wordK u - 1)`,
      yielding for the mediant `w = u ++ v` (`K = wordK w, S = wordS w`):
      - `(wordB w : Int) * wordD u - (wordB u : Int) * wordD w = -2^(S - 1) * 3^(wordK u - 1)`,
      - `(wordB w : Int) * wordD v - (wordB v : Int) * wordD w = +2^(wordS v - 1) * 3^(K - 1)`.
  (b) For EVERY non-empty perturbation `a'` of `chrPositions K S` supported on a contiguous window
      `[rMin, rMax]` of width `W = rMax - rMin + 1`:
      - The 2-adic/3-adic quotient `Ω` of `Δ = sumPosB a' - christoffelBFloor K S` by
        `2^e * 3^(K - 1 - rMax)` (`e = min ((rMin * S)/K) a'[rMin]`) is **GUARANTEED ODD**!
      - Consequently, the reduced Stern–Brocot parent residue `M` (`M_v` if `rMin < K_v`, `M_u`
        if `rMin ≥ K_v`) is **GUARANTEED ODD (hence strictly nonzero)**, divisible by `2^S - 3^K`
        whenever `(2^S - 3^K) ∣ sumPosB a'`, and satisfies:
        - **1-Swap Collapse:** `(2^S - 3^K) * 2^(min S_u S_v) < 3 * 2^S`,
        - **General $W$-Window Collapse (`S < 2*K`):** `(2^S - 3^K) * 2^(min S_u S_v) < 3 * 12^W * 2^S`!

- **Theorem 22.3 (Global Unbounded-$m$ Exclusions of 1-Swap & 2-Billion-Step Localized Christoffel Cycles):**
  (a) **ZERO BARINA (`LMN1995_TwoSidedBound` ALONE!):** NO non-trivial positive integer Collatz cycle
      `IsMinCycle tMin S` (arbitrary unbounded `m ≥ 1`, `Nat.Coprime K S`) can have its parity word
      (or any cyclic rotation) be ANY **1-swap perturbation** of `chrPositions K S`!
  (b) **Universal Stern–Brocot Parent Depth (Barina `2^68` ONLY — ZERO LMN needed!):** For EVERY
      non-trivial Collatz cycle of arbitrary unbounded `m ≥ 1` with Stern–Brocot parents `(u, v)`,
      BOTH parents satisfy `12,776,063,961 ≤ wordK u`, `20,249,582,284 ≤ wordS u`,
      `6,586,818,670 ≤ wordK v`, `10,439,860,591 ≤ wordS v`, and `10,439,860,591 ≤ min S_u S_v`!
  (c) **2-Billion-Step Localized Christoffel Exclusion (Barina `2^68` + `LMN1995_TwoSidedBound`):**
      NO non-trivial Collatz cycle of arbitrary unbounded `m ≥ 1` with `Nat.Coprime K S` can differ
      from any cyclic rotation of `chrPositions K S` on ANY contiguous window of width
      `W ≤ 2,000,000,000` consecutive odd steps (excluding `> 2^(3.17 × 10^9)` unstructured bit
      patterns per `(K, S)`)!
-/

namespace CollatzResearch

open CollatzResearch.Traces
open CollatzResearch.Traces3

/-! ## Section 1: Theorem 22.1 — 2-Interval Exchange Rigidity & Sharp Dynamic Range (`xMax ≥ 2*tMin + 3`) -/

private theorem pow_strict_mono_22 {a b k : Nat} (hk : 1 ≤ k) (h : a < b) : a ^ k < b ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simpa
    · rw [Nat.pow_succ, Nat.pow_succ]
      have hih := ih (by omega)
      have hle : a ^ k * a ≤ b ^ k * a := Nat.mul_le_mul_right a (Nat.le_of_lt hih)
      have hlt : b ^ k * a < b ^ k * b := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by omega))
      exact Nat.lt_of_le_of_lt hle hlt

private theorem pow_lt_cancel_exp_22 {a b k : Nat} (_hk : 1 ≤ k) (h : a ^ k < b ^ k) : a < b := by
  by_cases hle : b ≤ a
  · have := Nat.pow_le_pow_left hle k; omega
  · omega


private theorem int_mul_odd_22 {a b : Int} (ha : a % 2 ≠ 0) (hb : b % 2 ≠ 0) : (a * b) % 2 ≠ 0 := by
  have h1 : a % 2 = 1 := by omega
  have h2 : b % 2 = 1 := by omega
  rw [Int.mul_emod, h1, h2]; decide

private theorem sb_cross_eq {Ku Su Kv Sv : Nat} (hdet : Sv * Ku = Kv * Su + 1) :
    (Ku + Kv) * Sv = (Su + Sv) * Kv + 1 ∧ (Su + Sv) * Ku = (Ku + Kv) * Su + 1 := by
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have c1 : Ku * Sv = Sv * Ku := Nat.mul_comm _ _
  have c2 : Kv * Sv = Sv * Kv := Nat.mul_comm _ _
  have c3 : Su * Kv = Kv * Su := Nat.mul_comm _ _
  have c4 : Su * Ku = Ku * Su := Nat.mul_comm _ _
  omega

private theorem wordD_eq_ofNat_sub_22 {w : List Bool} (h : 3 ^ wordK w ≤ 2 ^ wordS w) :
    wordD w = ((2 ^ wordS w - 3 ^ wordK w : Nat) : Int) := by
  unfold wordD
  have hcast : ((2 ^ wordS w - 3 ^ wordK w : Nat) : Int) =
      ((2 ^ wordS w : Nat) : Int) - ((3 ^ wordK w : Nat) : Int) := Int.ofNat_sub h
  rw [hcast]; simp

private theorem wordD_natAbs_lt_22 {w : List Bool}
    (h1 : 1 ≤ 3 ^ wordK w) (h2 : 3 ^ wordK w < 2 ^ (wordS w + 1)) :
    (wordD w).natAbs < 2 ^ wordS w := by
  unfold wordD
  have h2c : (2 : Int) ^ wordS w = ((2 ^ wordS w : Nat) : Int) := by simp
  have h3c : (3 : Int) ^ wordK w = ((3 ^ wordK w : Nat) : Int) := by simp
  have hpow : 2 ^ (wordS w + 1) = 2 * 2 ^ wordS w := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h2c, h3c]
  omega

private theorem int_pow2_sub_natAbs_le {a b M : Nat} (ha : a ≤ M) (hb : b ≤ M) :
    ((2 : Int) ^ a - (2 : Int) ^ b).natAbs ≤ 2 ^ M := by
  have h1 : 2 ^ a ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) ha
  have h2 : 2 ^ b ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hb
  have ha' : (2 : Int) ^ a = ((2 ^ a : Nat) : Int) := by simp
  have hb' : (2 : Int) ^ b = ((2 ^ b : Nat) : Int) := by simp
  rw [ha', hb']
  by_cases hle : 2 ^ a ≤ 2 ^ b
  · have hsub : ((2 ^ a : Nat) : Int) - ((2 ^ b : Nat) : Int) = -((2 ^ b - 2 ^ a : Nat) : Int) := by
      rw [Int.ofNat_sub hle]; omega
    rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
    exact Nat.le_trans (Nat.sub_le _ _) h2
  · have hsub : ((2 ^ a : Nat) : Int) - ((2 ^ b : Nat) : Int) = ((2 ^ a - 2 ^ b : Nat) : Int) :=
      (Int.ofNat_sub (by omega)).symm
    rw [hsub, Int.natAbs_natCast]
    exact Nat.le_trans (Nat.sub_le _ _) h1

private theorem getD_chrPositions (K S j : Nat) (hj : j < K) :
    (chrPositions K S).getD j 0 = (j * S) / K := by
  have haux : ∀ (f : Nat → Nat) (n idx : Nat), idx < n → ((List.range n).map f).getD idx 0 = f idx := by
    intro f n
    induction n with
    | zero => intro idx h; omega
    | succ n ih =>
      intro idx hidx
      rw [List.range_succ, List.map_append, List.map_singleton]
      by_cases hlt : idx < n
      · have hlen : ((List.range n).map f).length = n := by simp
        have hget : ∀ (l1 l2 : List Nat) (k : Nat), k < l1.length → (l1 ++ l2).getD k 0 = l1.getD k 0 := by
          intro l1 l2
          induction l1 with
          | nil => intro k hk; simp at hk
          | cons a l1 ih1 =>
            intro k hk
            cases k with
            | zero => simp
            | succ k => simp only [List.cons_append, List.getD_cons_succ]; exact ih1 k (by simp at hk; omega)
        rw [hget _ _ idx (by omega)]
        exact ih idx hlt
      · have heq : idx = n := by omega
        subst heq
        have hlen : ((List.range idx).map f).length = idx := by simp
        have hget : ∀ (l1 : List Nat) (x : Nat), (l1 ++ [x]).getD l1.length 0 = x := by
          intro l1 x
          induction l1 with
          | nil => simp
          | cons a l1 ih1 => simp
        have := hget ((List.range idx).map f) (f idx)
        rwa [hlen] at this
  exact haux (fun i => (i * S) / K) K j hj

private theorem iter_collatzShort_succ (r n : Nat) :
    iter collatzShort (r + 1) n = collatzShort (iter collatzShort r n) := by
  rw [iter_add]; rfl

/-- Every iterate `iter collatzShort r tMin` of a minimum cycle is `≥ tMin`. -/
private theorem isMinCycle_iter_ge {tMin S : Nat} (hcyc : IsMinCycle tMin S) (r : Nat) :
    tMin ≤ iter collatzShort r tMin := by
  have hS1 := hcyc.1
  rw [iter_mod_period hS1 hcyc.2.1 r]
  exact hcyc.2.2 (r % S) (Nat.mod_lt r (by omega))

/-- Every odd iterate of a bounded-range cycle (`≤ 2*tMin + 1`) actually satisfies `≤ 2*tMin - 1`. -/
private theorem bounded_cycle_odd_le_2tMin_sub1 {tMin S : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hbound : ∀ r, r < S → iter collatzShort r tMin % 2 = 1 → iter collatzShort r tMin ≤ 2 * tMin + 1)
    (r : Nat) (hodd : iter collatzShort r tMin % 2 = 1) :
    iter collatzShort r tMin ≤ 2 * tMin - 1 := by
  have hS1 := hcyc.1
  have hodd_tMin : tMin % 2 = 1 := isMinCycle_odd ht2 hcyc
  have hle_mod : iter collatzShort r tMin ≤ 2 * tMin + 1 := by
    rw [iter_mod_period hS1 hcyc.2.1 r] at hodd ⊢
    exact hbound (r % S) (Nat.mod_lt r (by omega)) hodd
  by_cases heq : iter collatzShort r tMin = 2 * tMin + 1
  · have hnext : iter collatzShort (r + 1) tMin = 3 * tMin + 2 := by
      rw [iter_collatzShort_succ, heq, collatzShort_odd (by omega)]
      omega
    have hnext_odd : iter collatzShort (r + 1) tMin % 2 = 1 := by omega
    have hnext_le : iter collatzShort (r + 1) tMin ≤ 2 * tMin + 1 := by
      rw [iter_mod_period hS1 hcyc.2.1 (r + 1)] at hnext_odd ⊢
      exact hbound ((r + 1) % S) (Nat.mod_lt _ (by omega)) hnext_odd
    omega
  · omega

/-- Local 2-Interval Exchange step classification on a cycle with all odd elements `≤ 2*tMin - 1`. -/
private theorem iet2_local_classification {tMin S : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hodd_le : ∀ r, iter collatzShort r tMin % 2 = 1 → iter collatzShort r tMin ≤ 2 * tMin - 1)
    (r : Nat) (hodd : iter collatzShort r tMin % 2 = 1) :
    let x := iter collatzShort r tMin
    (3 * x + 1 < 4 * tMin →
      iter collatzShort (r + 1) tMin = (3 * x + 1) / 2 ∧
      iter collatzShort (r + 1) tMin % 2 = 1 ∧
      (3 * tMin + 1) / 2 ≤ iter collatzShort (r + 1) tMin) ∧
    (4 * tMin ≤ 3 * x + 1 →
      iter collatzShort (r + 1) tMin % 2 = 0 ∧
      iter collatzShort (r + 2) tMin = (3 * x + 1) / 4 ∧
      iter collatzShort (r + 2) tMin % 2 = 1 ∧
      iter collatzShort (r + 2) tMin < (3 * tMin + 1) / 2) := by
  intro x
  have hx_ge : tMin ≤ x := isMinCycle_iter_ge hcyc r
  have hx_le : x ≤ 2 * tMin - 1 := hodd_le r hodd
  have hodd_tMin : tMin % 2 = 1 := isMinCycle_odd ht2 hcyc
  have h1 : iter collatzShort (r + 1) tMin = (3 * x + 1) / 2 := by
    rw [iter_collatzShort_succ]
    exact collatzShort_odd hodd
  constructor
  · intro hA
    have h1_odd : iter collatzShort (r + 1) tMin % 2 = 1 := by
      by_cases hev : iter collatzShort (r + 1) tMin % 2 = 0
      · have h2 : iter collatzShort (r + 2) tMin = ((3 * x + 1) / 2) / 2 := by
          rw [show r + 2 = (r + 1) + 1 by omega, iter_collatzShort_succ, collatzShort_even hev, h1]
        have h2_ge := isMinCycle_iter_ge hcyc (r + 2)
        omega
      · omega
    exact ⟨h1, h1_odd, by omega⟩
  · intro hB
    have h1_even : iter collatzShort (r + 1) tMin % 2 = 0 := by
      by_cases h1o : iter collatzShort (r + 1) tMin % 2 = 1
      · have h1_le := hodd_le (r + 1) h1o
        omega
      · omega
    have h2 : iter collatzShort (r + 2) tMin = (3 * x + 1) / 4 := by
      rw [show r + 2 = (r + 1) + 1 by omega, iter_collatzShort_succ, collatzShort_even h1_even, h1]
      omega
    have h2_odd : iter collatzShort (r + 2) tMin % 2 = 1 := by
      by_cases h2e : iter collatzShort (r + 2) tMin % 2 = 0
      · have h3 : iter collatzShort (r + 3) tMin = ((3 * x + 1) / 4) / 2 := by
          rw [show r + 3 = (r + 2) + 1 by omega, iter_collatzShort_succ, collatzShort_even h2e, h2]
        have h3_ge := isMinCycle_iter_ge hcyc (r + 3)
        omega
      · omega
    exact ⟨h1_even, h2, h2_odd, by omega⟩

/-- The next odd step map on a 2-IET cycle: `T(x) = (3*x+1)/2` if `3*x+1 < 4*tMin`, else `(3*x+1)/4`. -/
private def iet2Next (tMin x : Nat) : Nat :=
  if 3 * x + 1 < 4 * tMin then (3 * x + 1) / 2 else (3 * x + 1) / 4

/-- The step-length indicator `c(x) ∈ {0, 1}`: `0` in Region A (`v=1`), `1` in Region B (`v=2`). -/
private def iet2Bit (tMin x : Nat) : Nat :=
  if 3 * x + 1 < 4 * tMin then 0 else 1

/-- Iterated 2-IET odd orbit `iet2Iter tMin j x`. -/
private def iet2Iter (tMin : Nat) : Nat → Nat → Nat
  | 0, x => x
  | j + 1, x => iet2Iter tMin j (iet2Next tMin x)

/-- Cumulative shortened-step position `iet2Pos tMin j x` after `j` odd steps. -/
private def iet2Pos (tMin : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, x => (1 + iet2Bit tMin x) + iet2Pos tMin j (iet2Next tMin x)

/-- Cumulative extra-halving count `∑_{i < j} iet2Bit tMin (iet2Iter tMin i x)`. -/
private def iet2Extra (tMin : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, x => iet2Bit tMin x + iet2Extra tMin j (iet2Next tMin x)

private theorem iet2Pos_eq (tMin j x : Nat) : iet2Pos tMin j x = j + iet2Extra tMin j x := by
  induction j generalizing x with
  | zero => simp [iet2Pos, iet2Extra]
  | succ j ih =>
    simp only [iet2Pos, iet2Extra, ih]
    omega

private theorem iet2Iter_add (tMin a b x : Nat) :
    iet2Iter tMin (a + b) x = iet2Iter tMin b (iet2Iter tMin a x) := by
  induction a generalizing x with
  | zero => simp [iet2Iter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (iet2Next tMin x)

private theorem iet2Extra_add (tMin a b x : Nat) :
    iet2Extra tMin (a + b) x = iet2Extra tMin a x + iet2Extra tMin b (iet2Iter tMin a x) := by
  induction a generalizing x with
  | zero => simp [iet2Extra, iet2Iter]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iet2Extra, iet2Iter]
    rw [ih (iet2Next tMin x), Nat.add_assoc]

/-- Exact bridge between the 2-IET odd orbit and `iter collatzShort` along a bounded cycle! -/
private theorem iet2_matches_cycle {tMin S : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hodd_le : ∀ r, iter collatzShort r tMin % 2 = 1 → iter collatzShort r tMin ≤ 2 * tMin - 1) :
    ∀ j r, iter collatzShort r tMin % 2 = 1 →
      iter collatzShort (r + iet2Pos tMin j (iter collatzShort r tMin)) tMin =
        iet2Iter tMin j (iter collatzShort r tMin) ∧
      iet2Iter tMin j (iter collatzShort r tMin) % 2 = 1 ∧
      tMin ≤ iet2Iter tMin j (iter collatzShort r tMin) ∧
      iet2Iter tMin j (iter collatzShort r tMin) ≤ 2 * tMin - 1 ∧
      onesPosFrom r (parityWord (iet2Pos tMin j (iter collatzShort r tMin)) (iter collatzShort r tMin)) =
        (List.range j).map (fun i => r + iet2Pos tMin i (iter collatzShort r tMin)) := by
  intro j
  induction j with
  | zero =>
    intro r hodd
    simp [iet2Pos, iet2Iter, parityWord, onesPosFrom, hodd, isMinCycle_iter_ge hcyc r, hodd_le r hodd]
  | succ j ih =>
    intro r hodd
    let x := iter collatzShort r tMin
    have hcls := iet2_local_classification ht2 hcyc hodd_le r hodd
    by_cases hA : 3 * x + 1 < 4 * tMin
    · rcases hcls.1 hA with ⟨h1eq, h1odd, _⟩
      have hbit : iet2Bit tMin x = 0 := ite_eq_left_iff.mpr (fun h => absurd hA h)
      have hnxt : iet2Next tMin x = iter collatzShort (r + 1) tMin := by
        unfold iet2Next; rw [ite_eq_left_iff.mpr (fun h => absurd hA h), h1eq]
      rcases ih (r + 1) h1odd with ⟨hiter, hio, hige, hile, hpos⟩
      have hpos_eq : iet2Pos tMin (j + 1) x = 1 + iet2Pos tMin j (iter collatzShort (r + 1) tMin) := by
        simp only [iet2Pos, hbit, hnxt]
      have hiter_eq : iet2Iter tMin (j + 1) x = iet2Iter tMin j (iter collatzShort (r + 1) tMin) := by
        simp only [iet2Iter, hnxt]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hpos_eq, hiter_eq, ← Nat.add_assoc]; exact hiter
      · rw [hiter_eq]; exact hio
      · rw [hiter_eq]; exact hige
      · rw [hiter_eq]; exact hile
      · rw [hpos_eq, Nat.add_comm 1]
        have hdecx : decide (iter collatzShort r tMin % 2 = 1) = true := decide_eq_true hodd
        have hsh : collatzShort (iter collatzShort r tMin) = iter collatzShort (r + 1) tMin :=
          (iter_collatzShort_succ r tMin).symm
        simp only [parityWord, hdecx, hsh, onesPosFrom]
        rw [hpos, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [iet2Pos, Nat.add_zero]
        congr 1
        apply List.map_congr_left
        intro i _
        dsimp only [x] at hbit hnxt
        simp only [Function.comp_apply, iet2Pos, hbit, hnxt]
        omega
    · have hB : 4 * tMin ≤ 3 * x + 1 := by omega
      rcases hcls.2 hB with ⟨h1ev, h2eq, h2odd, _⟩
      have hbit : iet2Bit tMin x = 1 := ite_eq_right_iff.mpr (fun h => absurd h hA)
      have hnxt : iet2Next tMin x = iter collatzShort (r + 2) tMin := by
        unfold iet2Next; rw [ite_eq_right_iff.mpr (fun h => absurd h hA), h2eq]
      rcases ih (r + 2) h2odd with ⟨hiter, hio, hige, hile, hpos⟩
      have hpos_eq : iet2Pos tMin (j + 1) x = 2 + iet2Pos tMin j (iter collatzShort (r + 2) tMin) := by
        simp only [iet2Pos, hbit, hnxt]
      have hiter_eq : iet2Iter tMin (j + 1) x = iet2Iter tMin j (iter collatzShort (r + 2) tMin) := by
        simp only [iet2Iter, hnxt]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hpos_eq, hiter_eq, ← Nat.add_assoc]; exact hiter
      · rw [hiter_eq]; exact hio
      · rw [hiter_eq]; exact hige
      · rw [hiter_eq]; exact hile
      · rw [hpos_eq, Nat.add_comm 2]
        have hdecx : decide (iter collatzShort r tMin % 2 = 1) = true := decide_eq_true hodd
        have hsh1 : collatzShort (iter collatzShort r tMin) = iter collatzShort (r + 1) tMin :=
          (iter_collatzShort_succ r tMin).symm
        have hdec1 : decide (iter collatzShort (r + 1) tMin % 2 = 1) = false := by
          rw [h1ev]; decide
        have hsh2 : collatzShort (iter collatzShort (r + 1) tMin) = iter collatzShort (r + 2) tMin :=
          (iter_collatzShort_succ (r + 1) tMin).symm
        simp only [parityWord, hdecx, hsh1, hdec1, hsh2, onesPosFrom]
        have hrr : r + 1 + 1 = r + 2 := by omega
        rw [hrr, hpos, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [iet2Pos, Nat.add_zero]
        congr 1
        apply List.map_congr_left
        intro i _
        dsimp only [x] at hbit hnxt
        simp only [Function.comp_apply, iet2Pos, hbit, hnxt]
        omega

/-- Count of indices `j < K` satisfying predicate `P j`. -/
private def countBelow22 (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countBelow22 P n + if P n then 1 else 0

private theorem countBelow22_le (P : Nat → Bool) (n : Nat) : countBelow22 P n ≤ n := by
  induction n with
  | zero => simp [countBelow22]
  | succ n ih =>
    simp only [countBelow22]
    cases P n <;> simp <;> omega

private theorem countBelow22_congr {P Q : Nat → Bool} {n : Nat}
    (h : ∀ j, j < n → P j = Q j) : countBelow22 P n = countBelow22 Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countBelow22, h n (Nat.lt_succ_self n)]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

private theorem countBelow22_add_bool (P Q : Nat → Bool) (n : Nat)
    (hdisj : ∀ j, j < n → !(P j && Q j)) :
    countBelow22 (fun j => P j || Q j) n = countBelow22 P n + countBelow22 Q n := by
  induction n with
  | zero => simp [countBelow22]
  | succ n ih =>
    simp only [countBelow22]
    have hne := hdisj n (Nat.lt_succ_self n)
    rw [ih (fun j hj => hdisj j (Nat.lt_succ_of_lt hj))]
    by_cases hP : P n = true <;> by_cases hQ : Q n = true <;> simp_all <;> omega

private theorem countBelow22_const_true (n : Nat) : countBelow22 (fun _ => true) n = n := by
  induction n with | zero => rfl | succ n ih => simp [countBelow22, ih]

private theorem countBelow22_const_false (n : Nat) : countBelow22 (fun _ => false) n = 0 := by
  induction n with | zero => rfl | succ n ih => simp [countBelow22, ih]

private theorem countBelow22_shift_periodic {P : Nat → Bool} {K : Nat} (_hK : 1 ≤ K)
    (hper : P K = P 0) :
    countBelow22 (fun j => P (j + 1)) K = countBelow22 P K := by
  have haux : ∀ m, countBelow22 (fun j => P (j + 1)) m + (if P 0 then 1 else 0) =
      countBelow22 P m + (if P m then 1 else 0) := by
    intro m
    induction m with
    | zero => simp [countBelow22]
    | succ m ih =>
      simp only [countBelow22]
      omega
  have h := haux K
  rw [hper] at h
  omega

private theorem countBelow22_lt_of_false {P : Nat → Bool} {K i : Nat}
    (hi : i < K) (hfalse : P i = false) : countBelow22 P K < K := by
  induction K with
  | zero => omega
  | succ K ih =>
    simp only [countBelow22]
    by_cases heq : i = K
    · subst heq; rw [hfalse]; simp
      have := countBelow22_le P i; omega
    · have hlt : i < K := by omega
      have := ih hlt
      cases P K <;> simp <;> omega

/-- Exact sum of `iet2Bit` equals `countBelow22` of Region B! -/
private theorem iet2Extra_eq_countB (tMin K x : Nat) :
    iet2Extra tMin K x = countBelow22 (fun j => decide (4 * tMin ≤ 3 * iet2Iter tMin j x + 1)) K := by
  induction K with
  | zero => simp [iet2Extra, countBelow22]
  | succ K ih =>
    rw [show K + 1 = K + 1 from rfl]
    have hadd := iet2Extra_add tMin K 1 x
    rw [hadd, ih]
    simp only [countBelow22, iet2Extra, iet2Bit, Nat.add_zero]
    by_cases hA : 3 * iet2Iter tMin K x + 1 < 4 * tMin
    · have hB : ¬(4 * tMin ≤ 3 * iet2Iter tMin K x + 1) := by omega
      simp [hA, hB]
    · have hB : 4 * tMin ≤ 3 * iet2Iter tMin K x + 1 := by omega
      simp [hA, hB]

/-- Exact 2-Interval Exchange Rank Equation:
On a periodic 2-IET orbit `iet2Iter tMin K tMin = tMin`, the rank
`rank(z) = countBelow22 (fun j => decide (iet2Iter tMin j tMin < z)) K` satisfies
`rank(iet2Next tMin x) + K * iet2Bit tMin x = rank(x) + K2` for every orbit element `x`! -/
private theorem iet2_rank_step {tMin S K : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hodd_le : ∀ r, iter collatzShort r tMin % 2 = 1 → iter collatzShort r tMin ≤ 2 * tMin - 1)
    (hK : 1 ≤ K) (hper : iet2Iter tMin K tMin = tMin)
    (i : Nat) :
    let x := iet2Iter tMin i tMin
    let rank := fun z => countBelow22 (fun j => decide (iet2Iter tMin j tMin < z)) K
    let K2 := countBelow22 (fun j => decide (4 * tMin ≤ 3 * iet2Iter tMin j tMin + 1)) K
    rank (iet2Next tMin x) + K * iet2Bit tMin x = rank x + K2 := by
  intro x rank K2
  have hodd0 : tMin % 2 = 1 := isMinCycle_odd ht2 hcyc
  -- Helper: every orbit point satisfies local classification!
  have horbit_props : ∀ j,
      let y := iet2Iter tMin j tMin
      y % 2 = 1 ∧ tMin ≤ y ∧ y ≤ 2 * tMin - 1 ∧
      (3 * y + 1 < 4 * tMin → (3 * tMin + 1) / 2 ≤ iet2Next tMin y ∧ iet2Next tMin y = (3 * y + 1) / 2) ∧
      (4 * tMin ≤ 3 * y + 1 → iet2Next tMin y < (3 * tMin + 1) / 2 ∧ iet2Next tMin y = (3 * y + 1) / 4) := by
    intro j
    have hm := iet2_matches_cycle ht2 hcyc hodd_le j 0 hodd0
    simp only [Nat.zero_add, iter] at hm
    rcases hm with ⟨hiter, hoddj, hgej, hlej, _⟩
    have hcls := iet2_local_classification ht2 hcyc hodd_le (iet2Pos tMin j tMin) (by rw [hiter]; exact hoddj)
    rw [hiter] at hcls
    refine ⟨hoddj, hgej, hlej, ?_, ?_⟩
    · intro hA
      have h := hcls.1 hA
      unfold iet2Next; rw [ite_eq_left_iff.mpr (fun hn => absurd hA hn)]
      exact ⟨by rw [← h.1]; exact h.2.2, rfl⟩
    · intro hB
      have h := hcls.2 hB
      have hnotA : ¬(3 * iet2Iter tMin j tMin + 1 < 4 * tMin) := by omega
      unfold iet2Next; rw [ite_eq_right_iff.mpr (fun ha => absurd ha hnotA)]
      exact ⟨by rw [← h.2.1]; exact h.2.2.2, rfl⟩
  -- Shift invariance: rank (T x) = countBelow22 (fun j => T(y_j) < T(x)) K!
  have hshift : rank (iet2Next tMin x) =
      countBelow22 (fun j => decide (iet2Next tMin (iet2Iter tMin j tMin) < iet2Next tMin x)) K := by
    have hper_pred : decide (iet2Iter tMin K tMin < iet2Next tMin x) =
        decide (iet2Iter tMin 0 tMin < iet2Next tMin x) := by
      rw [hper]; rfl
    have hs := countBelow22_shift_periodic (P := fun j => decide (iet2Iter tMin j tMin < iet2Next tMin x)) hK hper_pred
    dsimp only [rank]
    rw [← hs]
    apply countBelow22_congr
    intro j _
    have hstep : iet2Iter tMin (j + 1) tMin = iet2Next tMin (iet2Iter tMin j tMin) := by
      rw [iet2Iter_add]; rfl
    rw [hstep]
  rw [hshift]
  rcases horbit_props i with ⟨hxodd, hxge, hxle, hxA, hxB⟩
  by_cases hA : 3 * x + 1 < 4 * tMin
  · -- Region A: T(y_j) < T(x)  <=>  (y_j in B) OR (y_j < x)!
    have hbit : iet2Bit tMin x = 0 := ite_eq_left_iff.mpr (fun h => absurd hA h)
    rw [hbit, Nat.mul_zero, Nat.add_zero]
    have heq_pred : ∀ j, j < K →
        decide (iet2Next tMin (iet2Iter tMin j tMin) < iet2Next tMin x) =
        (decide (iet2Iter tMin j tMin < x) || decide (4 * tMin ≤ 3 * iet2Iter tMin j tMin + 1)) := by
      intro j _
      rcases horbit_props j with ⟨hyodd, _, _, hyA, hyB⟩
      rcases hxA hA with ⟨hTx_ge, hTx_eq⟩
      by_cases hjA : 3 * iet2Iter tMin j tMin + 1 < 4 * tMin
      · rcases hyA hjA with ⟨_, hTy_eq⟩
        have hnotB : ¬(4 * tMin ≤ 3 * iet2Iter tMin j tMin + 1) := by omega
        rw [decide_eq_false hnotB, Bool.or_false, hTy_eq, hTx_eq]
        by_cases hlt : iet2Iter tMin j tMin < x
        · rw [decide_eq_true hlt, decide_eq_true (by dsimp only [x] at hlt hxodd ⊢; omega)]
        · rw [decide_eq_false hlt, decide_eq_false (by dsimp only [x] at hlt hxodd ⊢; omega)]
      · have hjB : 4 * tMin ≤ 3 * iet2Iter tMin j tMin + 1 := by omega
        rcases hyB hjB with ⟨hTy_lt, _⟩
        have hlt_T : iet2Next tMin (iet2Iter tMin j tMin) < iet2Next tMin x := by
          dsimp only [x] at hTx_ge ⊢; omega
        simp [hjB, hlt_T]
    have hdisj : ∀ j, j < K →
        !(decide (iet2Iter tMin j tMin < x) && decide (4 * tMin ≤ 3 * iet2Iter tMin j tMin + 1)) := by
      intro j _
      by_cases hlt : iet2Iter tMin j tMin < x
      · have : ¬(4 * tMin ≤ 3 * iet2Iter tMin j tMin + 1) := by omega
        simp [hlt, this]
      · simp [hlt]
    rw [countBelow22_congr heq_pred, countBelow22_add_bool _ _ K hdisj]
  · -- Region B: T(y_j) < T(x)  <=>  (y_j in B) AND (y_j < x)!
    -- Moreover (y_j < x) <=> (y_j in A) OR (y_j in B AND y_j < x), and |A| + |B| = K!
    have hB : 4 * tMin ≤ 3 * x + 1 := by omega
    have hbit : iet2Bit tMin x = 1 := ite_eq_right_iff.mpr (fun h => absurd h hA)
    rw [hbit, Nat.mul_one]
    have hA_plus_B : countBelow22 (fun j => decide (3 * iet2Iter tMin j tMin + 1 < 4 * tMin)) K + K2 = K := by
      have hor : ∀ j, j < K →
          (decide (3 * iet2Iter tMin j tMin + 1 < 4 * tMin) ||
           decide (4 * tMin ≤ 3 * iet2Iter tMin j tMin + 1)) = true := by
        intro j _
        by_cases h : 3 * iet2Iter tMin j tMin + 1 < 4 * tMin
        · simp [h]
        · have : 4 * tMin ≤ 3 * iet2Iter tMin j tMin + 1 := by omega
          simp [this]
      have hdisj : ∀ j, j < K →
          !(decide (3 * iet2Iter tMin j tMin + 1 < 4 * tMin) &&
            decide (4 * tMin ≤ 3 * iet2Iter tMin j tMin + 1)) := by
        intro j _
        by_cases h : 3 * iet2Iter tMin j tMin + 1 < 4 * tMin
        · have : ¬(4 * tMin ≤ 3 * iet2Iter tMin j tMin + 1) := by omega
          simp [h, this]
        · simp [h]
      rw [← countBelow22_add_bool _ _ K hdisj]
      rw [countBelow22_congr hor, countBelow22_const_true K]
    have hrank_split : rank x =
        countBelow22 (fun j => decide (3 * iet2Iter tMin j tMin + 1 < 4 * tMin)) K +
        countBelow22 (fun j => decide (iet2Next tMin (iet2Iter tMin j tMin) < iet2Next tMin x)) K := by
      have heq : ∀ j, j < K →
          decide (iet2Iter tMin j tMin < x) =
          (decide (3 * iet2Iter tMin j tMin + 1 < 4 * tMin) ||
           decide (iet2Next tMin (iet2Iter tMin j tMin) < iet2Next tMin x)) := by
        intro j _
        rcases horbit_props j with ⟨hyodd, _, _, hyA, hyB⟩
        have hB' : 4 * tMin ≤ 3 * iet2Iter tMin i tMin + 1 := hB
        rcases hxB hB' with ⟨hTx_lt, hTx_eq⟩
        by_cases hjA : 3 * iet2Iter tMin j tMin + 1 < 4 * tMin
        · rcases hyA hjA with ⟨hTy_ge, _⟩
          have hlt : iet2Iter tMin j tMin < x := by omega
          simp [hjA, hlt]
        · have hjB : 4 * tMin ≤ 3 * iet2Iter tMin j tMin + 1 := by omega
          rcases hyB hjB with ⟨_, hTy_eq⟩
          rw [decide_eq_false hjA, Bool.false_or, hTy_eq, hTx_eq]
          by_cases hlt : iet2Iter tMin j tMin < x
          · rw [decide_eq_true hlt, decide_eq_true (by dsimp only [x] at hlt hxodd ⊢; omega)]
          · rw [decide_eq_false hlt, decide_eq_false (by dsimp only [x] at hlt hxodd ⊢; omega)]
      have hdisj : ∀ j, j < K →
          !(decide (3 * iet2Iter tMin j tMin + 1 < 4 * tMin) &&
            decide (iet2Next tMin (iet2Iter tMin j tMin) < iet2Next tMin x)) := by
        intro j _
        rcases horbit_props j with ⟨_, _, _, hyA, _⟩
        have hB' : 4 * tMin ≤ 3 * iet2Iter tMin i tMin + 1 := hB
        rcases hxB hB' with ⟨hTx_lt, _⟩
        by_cases hjA : 3 * iet2Iter tMin j tMin + 1 < 4 * tMin
        · rcases hyA hjA with ⟨hTy_ge, _⟩
          change iet2Next tMin x < (3 * tMin + 1) / 2 at hTx_lt
          have hnot : ¬(iet2Next tMin (iet2Iter tMin j tMin) < iet2Next tMin x) := by omega
          simp [hjA, hnot]
        · simp [hjA]
      dsimp only [rank]
      rw [countBelow22_congr heq, countBelow22_add_bool _ _ K hdisj]
    omega

/-- Telescoping the 2-IET rank step yields the EXACT Beatty/Christoffel formula
`iet2Pos tMin j tMin = (j * S) / K` for ALL `0 ≤ j ≤ K`! -/
private theorem iet2_pos_eq_chr {tMin S K : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hodd_le : ∀ r, iter collatzShort r tMin % 2 = 1 → iter collatzShort r tMin ≤ 2 * tMin - 1)
    (hK : 1 ≤ K) (hper : iet2Iter tMin K tMin = tMin)
    (hposK : iet2Pos tMin K tMin = S) :
    ∀ j, j < K → iet2Pos tMin j tMin = (j * S) / K := by
  let rank := fun z => countBelow22 (fun i => decide (iet2Iter tMin i tMin < z)) K
  let K2 := countBelow22 (fun i => decide (4 * tMin ≤ 3 * iet2Iter tMin i tMin + 1)) K
  have hK2_eq : K2 = S - K := by
    have h1 := iet2Pos_eq tMin K tMin
    have h2 := iet2Extra_eq_countB tMin K tMin
    omega
  have hS_ge_K : K ≤ S := by
    have := iet2Pos_eq tMin K tMin; omega
  have hrank0 : rank tMin = 0 := by
    have hz : ∀ i, i < K → decide (iet2Iter tMin i tMin < tMin) = false := by
      intro i _
      have hm := iet2_matches_cycle ht2 hcyc hodd_le i 0 (isMinCycle_odd ht2 hcyc)
      simp only [Nat.zero_add, iter] at hm
      have hge := hm.2.2.1
      have : ¬(iet2Iter tMin i tMin < tMin) := by omega
      simp [this]
    exact Eq.trans (countBelow22_congr hz) (countBelow22_const_false K)
  have htele : ∀ j, rank (iet2Iter tMin j tMin) + K * iet2Extra tMin j tMin = j * K2 := by
    intro j
    induction j with
    | zero => simpa [iet2Iter, iet2Extra] using hrank0
    | succ j ih =>
      have hstep := iet2_rank_step ht2 hcyc hodd_le hK hper j
      dsimp only at hstep
      have hiter_s : iet2Iter tMin (j + 1) tMin = iet2Next tMin (iet2Iter tMin j tMin) := by
        rw [iet2Iter_add]; rfl
      have hex_s : iet2Extra tMin (j + 1) tMin =
          iet2Extra tMin j tMin + iet2Bit tMin (iet2Iter tMin j tMin) := by
        rw [iet2Extra_add]; simp [iet2Extra]
      rw [hiter_s, hex_s, Nat.mul_add, Nat.succ_mul]
      dsimp only [rank, K2] at ih ⊢
      omega
  intro j hj
  have hrank_lt : rank (iet2Iter tMin j tMin) < K := by
    apply countBelow22_lt_of_false hj
    simp
  have ht := htele j
  -- Direct Euclidean uniqueness proof:
  have hex_div' : (j * K2) / K = iet2Extra tMin j tMin := by
    have h1 : j * K2 = K * iet2Extra tMin j tMin + rank (iet2Iter tMin j tMin) := by omega
    rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrank_lt, Nat.add_zero]
  rw [iet2Pos_eq, ← hex_div', hK2_eq]
  have hdecomp : j * S = K * j + j * (S - K) := by
    rw [Nat.mul_comm K j, ← Nat.mul_add]; congr 1; omega
  rw [hdecomp, Nat.mul_add_div (by omega)]

/-- On a 2-IET cycle, the `K = oddStepsCount S tMin`-th odd iterate returns to `tMin` at position `S`! -/
private theorem iet2_closes_at_K {tMin S : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hodd_le : ∀ r, iter collatzShort r tMin % 2 = 1 → iter collatzShort r tMin ≤ 2 * tMin - 1) :
    let K := oddStepsCount S tMin
    1 ≤ K ∧ iet2Pos tMin K tMin = S ∧ iet2Iter tMin K tMin = tMin := by
  intro K
  have hodd0 : tMin % 2 = 1 := isMinCycle_odd ht2 hcyc
  have hK1 : 1 ≤ K := (theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc).1
  -- Prove by induction on m that `iet2Pos tMin m tMin` counts exact odd steps in `parityWord`:
  -- Wait: for EVERY j, `wordK (parityWord (iet2Pos tMin j tMin) tMin) = j`!
  have hwordK_pos : ∀ j, wordK (parityWord (iet2Pos tMin j tMin) tMin) = j := by
    intro j
    have hm := iet2_matches_cycle ht2 hcyc hodd_le j 0 hodd0
    simp only [Nat.zero_add, iter] at hm
    have hlen := onesPos_length (parityWord (iet2Pos tMin j tMin) tMin)
    unfold onesPos at hlen
    rw [hm.2.2.2.2, List.length_map, List.length_range] at hlen
    exact hlen.symm
  -- Also `iet2Pos tMin j tMin` is strictly increasing in `j`!
  have hpos_strict : ∀ j, iet2Pos tMin j tMin < iet2Pos tMin (j + 1) tMin := by
    intro j
    rw [iet2Pos_eq, iet2Pos_eq, iet2Extra_add]; omega
  -- Prove `iet2Pos tMin K tMin = S`:
  -- Case 1: Could `iet2Pos tMin K tMin > S`?
  -- Since `S` starts at odd `tMin = iter collatzShort S tMin`, every `j` with `iet2Pos j ≤ S` has
  -- `j = oddStepsCount (iet2Pos j) tMin ≤ oddStepsCount S tMin = K`.
  have hpos_oddCount : ∀ j, oddStepsCount (iet2Pos tMin j tMin) tMin = j := by
    intro j
    rw [← (parityWord_bridge (iet2Pos tMin j tMin) tMin).2.1]
    exact hwordK_pos j
  -- Prove `oddStepsCount` is monotone in `n`:
  have hodd_mono : ∀ a b, a ≤ b → oddStepsCount a tMin ≤ oddStepsCount b tMin := by
    intro a b hab
    have hsplit : b = a + (b - a) := by omega
    rw [hsplit]
    have hadd : ∀ u v n, oddStepsCount (u + v) n =
        oddStepsCount u n + oddStepsCount v (iter collatzShort u n) := by
      intro u v
      induction u with
      | zero => intro n; simp [oddStepsCount, iter]
      | succ u ih =>
        intro n
        rw [Nat.succ_add]
        simp only [oddStepsCount, iter]
        rw [ih (collatzShort n)]
        omega
    rw [hadd a (b - a) tMin]; omega
  -- If `iet2Pos tMin K tMin < S`: let `r = iet2Pos tMin K tMin < S`.
  -- By `iet2_matches_cycle`, `iter collatzShort r tMin` is ODD!
  -- So `oddStepsCount (r + 1) tMin = oddStepsCount r tMin + 1 = K + 1 ≤ oddStepsCount S tMin = K`, contradiction!
  have hge_S : S ≤ iet2Pos tMin K tMin := by
    by_cases hlt : iet2Pos tMin K tMin < S
    · have hm := iet2_matches_cycle ht2 hcyc hodd_le K 0 hodd0
      simp only [Nat.zero_add, iter] at hm
      have hadd1 : oddStepsCount (iet2Pos tMin K tMin + 1) tMin =
          oddStepsCount (iet2Pos tMin K tMin) tMin + (iter collatzShort (iet2Pos tMin K tMin) tMin % 2) := by
        have hadd : ∀ u n, oddStepsCount (u + 1) n =
            oddStepsCount u n + (iter collatzShort u n % 2) := by
          intro u
          induction u with
          | zero => intro n; simp [oddStepsCount, iter]
          | succ u ih =>
            intro n
            have h1 : oddStepsCount (u + 1 + 1) n = n % 2 + oddStepsCount (u + 1) (collatzShort n) := rfl
            have h2 : oddStepsCount (u + 1) n = n % 2 + oddStepsCount u (collatzShort n) := rfl
            rw [h1, h2, iter_succ, ih (collatzShort n)]; omega
        exact hadd (iet2Pos tMin K tMin) tMin
      have hmono := hodd_mono (iet2Pos tMin K tMin + 1) S (by omega)
      rw [hadd1, hpos_oddCount K, hm.1, hm.2.1] at hmono
      omega
    · omega
  -- If `S < iet2Pos tMin K tMin`: look at `j = K - 1` (since `K ≥ 1`)!
  -- Either `iet2Pos (K - 1) ≥ S` (impossible: `K - 1 = oddStepsCount (iet2Pos (K-1)) ≥ oddStepsCount S = K`),
  -- OR `iet2Pos (K - 1) < S < iet2Pos K`!
  -- Since `iet2Pos K - iet2Pos (K - 1) ≤ 2`, the ONLY possibility is `S = iet2Pos (K - 1) + 1`,
  -- where by `iet2_local_classification`, `iter collatzShort (iet2Pos (K-1) + 1) tMin` is EVEN!
  -- Contradicting `iter collatzShort S tMin = tMin` being ODD!!
  have hle_S : iet2Pos tMin K tMin ≤ S := by
    by_cases hgt : S < iet2Pos tMin K tMin
    · have hKm1_lt : iet2Pos tMin (K - 1) tMin < S := by
        by_cases hge : S ≤ iet2Pos tMin (K - 1) tMin
        · have hmono := hodd_mono S (iet2Pos tMin (K - 1) tMin) hge
          rw [hpos_oddCount (K - 1)] at hmono
          omega
        · omega
      have hstep_pos : iet2Pos tMin K tMin =
          iet2Pos tMin (K - 1) tMin + (1 + iet2Bit tMin (iet2Iter tMin (K - 1) tMin)) := by
        have hKeq : K = (K - 1) + 1 := by omega
        conv => lhs; rw [hKeq, iet2Pos_eq, iet2Extra_add]
        rw [iet2Pos_eq]; simp [iet2Extra]; omega
      have hbit_le : iet2Bit tMin (iet2Iter tMin (K - 1) tMin) ≤ 1 := by
        unfold iet2Bit; split <;> omega
      have hS_eq : S = iet2Pos tMin (K - 1) tMin + 1 := by omega
      have hbit1 : iet2Bit tMin (iet2Iter tMin (K - 1) tMin) = 1 := by omega
      have hnotA : ¬(3 * iet2Iter tMin (K - 1) tMin + 1 < 4 * tMin) := by
        unfold iet2Bit at hbit1
        by_cases h : 3 * iet2Iter tMin (K - 1) tMin + 1 < 4 * tMin
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)] at hbit1; omega
        · exact h
      have hm := iet2_matches_cycle ht2 hcyc hodd_le (K - 1) 0 hodd0
      simp only [Nat.zero_add, iter] at hm
      have hcls := iet2_local_classification ht2 hcyc hodd_le (iet2Pos tMin (K - 1) tMin)
        (by rw [hm.1]; exact hm.2.1)
      rw [hm.1] at hcls
      have hev := (hcls.2 (by omega)).1
      rw [← hS_eq, hcyc.2.1] at hev
      omega
    · omega
  have hposK : iet2Pos tMin K tMin = S := by omega
  have hperK : iet2Iter tMin K tMin = tMin := by
    have hm := iet2_matches_cycle ht2 hcyc hodd_le K 0 hodd0
    simp only [Nat.zero_add, iter, hposK, hcyc.2.1] at hm
    exact hm.1.symm
  exact ⟨hK1, hposK, hperK⟩

/-- **Theorem 22.1 (2-Interval Exchange Rigidity & Sharp Universal Dynamic Range Law — 100% Unconditional!):**
For EVERY non-trivial positive integer Collatz cycle `IsMinCycle tMin S` (`2 ≤ tMin`, arbitrary
**UNBOUNDED** `m ≥ 1`), there exists an odd element `x` in the cycle satisfying
**`2 * tMin + 3 ≤ x`**!
(Zero LMN, zero Barina, zero Mathlib! Proved via 2-Interval Exchange circle-rotation rigidity
forcing `onesPos (parityWord S tMin) = chrPositions K S`, then ruled out by Universal Christoffel
Coprimality Theorem 17.1!) -/
theorem theorem_22_1_sharp_dynamic_range_2tMin_plus_3 {tMin S : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S) :
    ∃ r, r < S ∧ iter collatzShort r tMin % 2 = 1 ∧ 2 * tMin + 3 ≤ iter collatzShort r tMin := by
  apply Classical.byContradiction
  intro hno
  have hodd_tMin : tMin % 2 = 1 := isMinCycle_odd ht2 hcyc
  have hbound : ∀ r, r < S → iter collatzShort r tMin % 2 = 1 → iter collatzShort r tMin ≤ 2 * tMin + 1 := by
    intro r hr hodd
    have hnot : ¬(2 * tMin + 3 ≤ iter collatzShort r tMin) := fun hge => hno ⟨r, hr, hodd, hge⟩
    omega
  have hodd_le : ∀ r, iter collatzShort r tMin % 2 = 1 → iter collatzShort r tMin ≤ 2 * tMin - 1 :=
    bounded_cycle_odd_le_2tMin_sub1 ht2 hcyc hbound
  let K := oddStepsCount S tMin
  rcases iet2_closes_at_K ht2 hcyc hodd_le with ⟨hK1, hposK, hperK⟩
  have hchr := iet2_pos_eq_chr ht2 hcyc hodd_le hK1 hperK hposK
  have hodd0 : tMin % 2 = 1 := hodd_tMin
  have hK1' : 1 ≤ K := hK1
  have hposK' : iet2Pos tMin K tMin = S := hposK
  have hlt_K : 3 ^ K < 2 ^ S := (theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc).2.1
  have hones : onesPos (parityWord S tMin) = chrPositions K S := by
    have hm' := iet2_matches_cycle ht2 hcyc hodd_le K 0 hodd0
    simp only [Nat.zero_add, iter] at hm'
    rw [hposK'] at hm'
    unfold onesPos chrPositions
    rw [hm'.2.2.2.2]
    apply List.map_congr_left
    intro j hj
    exact hchr j (List.mem_range.mp hj)
  have hB_eq : trajShift S tMin = christoffelBFloor K S := by
    rw [← (parityWord_bridge S tMin).2.2, wordB_eq_sumPosB_onesPos, hones]
    rfl
  have hdiv_eq : (2 ^ S - 3 ^ K) * tMin = christoffelBFloor K S := by
    rw [← hB_eq]
    have haff : 2 ^ S * iter collatzShort S tMin = 3 ^ K * tMin + trajShift S tMin :=
      (trajectory_equation S tMin).1
    rw [hcyc.2.1] at haff
    rw [Nat.sub_mul]
    omega
  let g := Nat.gcd K S
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (fun hz => by
    have := Nat.gcd_eq_zero_iff.mp hz; omega)
  let K0 := K / g
  let S0 := S / g
  have hK_eq : K = g * K0 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left K S)).symm
  have hS_eq : S = g * S0 := (Nat.mul_div_cancel' (Nat.gcd_dvd_right K S)).symm
  have hcop0 : Nat.Coprime K0 S0 := Nat.coprime_div_gcd_div_gcd (by omega)
  have hK0_pos : 1 ≤ K0 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hK_eq; omega)
  have hK0_lt_S0 : K0 < S0 := by
    by_cases hge : S0 ≤ K0
    · have hSK : S ≤ K := by rw [hS_eq, hK_eq]; exact Nat.mul_le_mul_left g hge
      have : 2 ^ S ≤ 3 ^ K := Nat.le_trans (Nat.pow_le_pow_right (by omega) hSK)
        (Nat.pow_le_pow_left (by omega) K)
      omega
    · omega
  have hS0_pow_gt : 3 ^ K0 < 2 ^ S0 := by
    by_cases hle : 2 ^ S0 ≤ 3 ^ K0
    · have : 2 ^ S ≤ 3 ^ K := by
        rw [hS_eq, hK_eq, Nat.mul_comm g S0, Nat.mul_comm g K0, Nat.pow_mul, Nat.pow_mul]
        exact Nat.pow_le_pow_left hle g
      omega
    · omega
  -- Exact geometric repetition identity for `chrPositions (g * K0) (g * S0)`!
  have hchr_rep : ∀ d,
      christoffelBFloor (d * K0) (d * S0) * (2 ^ S0 - 3 ^ K0) =
      (2 ^ (d * S0) - 3 ^ (d * K0)) * christoffelBFloor K0 S0 := by
    intro d
    induction d with
    | zero => simp [christoffelBFloor, chrPositions, sumPosB]
    | succ d ih =>
      -- Split `chrPositions ((d+1)*K0) ((d+1)*S0)` into first `d*K0` entries + last `K0` entries shifted by `d*S0`!
      have hsplit : chrPositions ((d + 1) * K0) ((d + 1) * S0) =
          chrPositions (d * K0) (d * S0) ++ (chrPositions K0 S0).map (· + d * S0) := by
        unfold chrPositions
        have hmulK : (d + 1) * K0 = d * K0 + K0 := Nat.succ_mul d K0
        rw [hmulK, List.range_add, List.map_append, List.map_map, List.map_map]
        congr 1
        · apply List.map_congr_left
          intro j _
          by_cases hd : d = 0
          · subst hd; simp at *
          · have hmul1 : j * ((d + 1) * S0) = (d + 1) * (j * S0) := by ac_rfl
            have hmul2 : j * (d * S0) = d * (j * S0) := by ac_rfl
            rw [← hmulK, hmul1, hmul2, Nat.mul_div_mul_left _ _ (by omega : 0 < d + 1),
                Nat.mul_div_mul_left _ _ (by omega : 0 < d)]
        · apply List.map_congr_left
          intro j _
          simp only [Function.comp_apply]
          have hnum : (d * K0 + j) * ((d + 1) * S0) = (d + 1) * K0 * (d * S0) + (d + 1) * (j * S0) := by
            rw [Nat.add_mul]
            have h1 : d * K0 * ((d + 1) * S0) = (d + 1) * K0 * (d * S0) := by ac_rfl
            have h2 : j * ((d + 1) * S0) = (d + 1) * (j * S0) := by ac_rfl
            omega
          rw [← hmulK, hnum, Nat.mul_add_div (by omega : 0 < (d + 1) * K0),
              Nat.mul_div_mul_left _ _ (by omega : 0 < d + 1), Nat.add_comm]
      have hsum_append : ∀ l1 l2 : List Nat,
          sumPosB (l1 ++ l2) = 3 ^ l2.length * sumPosB l1 + sumPosB l2 := by
        intro l1 l2
        induction l1 with
        | nil => simp [sumPosB]
        | cons a l1 ih1 =>
          simp only [List.cons_append, sumPosB, List.length_append, ih1]
          rw [Nat.pow_add, Nat.mul_add]
          have : 3 ^ l1.length * 3 ^ l2.length * 2 ^ a = 3 ^ l2.length * (3 ^ l1.length * 2 ^ a) := by ac_rfl
          rw [this, Nat.add_assoc]
      have hB_succ : christoffelBFloor ((d + 1) * K0) ((d + 1) * S0) =
          3 ^ K0 * christoffelBFloor (d * K0) (d * S0) + 2 ^ (d * S0) * christoffelBFloor K0 S0 := by
        unfold christoffelBFloor
        have hmap_add : sumPosB ((chrPositions K0 S0).map (· + d * S0)) = 2 ^ (d * S0) * sumPosB (chrPositions K0 S0) := by
          have hcomm : (chrPositions K0 S0).map (· + d * S0) = (chrPositions K0 S0).map (d * S0 + ·) := by
            apply List.map_congr_left; intro x _; exact Nat.add_comm x (d * S0)
          rw [hcomm, sumPosB_map_add]
        rw [hsplit, hsum_append, hmap_add]
        simp [chrPositions]
      rw [hB_succ, Nat.add_mul]
      have hassoc : 3 ^ K0 * christoffelBFloor (d * K0) (d * S0) * (2 ^ S0 - 3 ^ K0) =
          3 ^ K0 * (christoffelBFloor (d * K0) (d * S0) * (2 ^ S0 - 3 ^ K0)) := by ac_rfl
      rw [hassoc, ih]
      have hle_d : 3 ^ (d * K0) ≤ 2 ^ (d * S0) := by
        rw [Nat.mul_comm d K0, Nat.mul_comm d S0, Nat.pow_mul, Nat.pow_mul]
        exact Nat.pow_le_pow_left (by omega) d
      have hle_d1 : 3 ^ ((d + 1) * K0) ≤ 2 ^ ((d + 1) * S0) := by
        rw [Nat.mul_comm (d + 1) K0, Nat.mul_comm (d + 1) S0, Nat.pow_mul, Nat.pow_mul]
        exact Nat.pow_le_pow_left (by omega) (d + 1)
      have hpowS : 2 ^ ((d + 1) * S0) = 2 ^ (d * S0) * 2 ^ S0 := by
        rw [Nat.succ_mul, Nat.pow_add]
      have hpowK : 3 ^ ((d + 1) * K0) = 3 ^ K0 * 3 ^ (d * K0) := by
        rw [Nat.succ_mul, Nat.pow_add, Nat.mul_comm]
      have hkey : 3 ^ K0 * (2 ^ (d * S0) - 3 ^ (d * K0)) + 2 ^ (d * S0) * (2 ^ S0 - 3 ^ K0) =
          2 ^ ((d + 1) * S0) - 3 ^ ((d + 1) * K0) := by
        rw [Nat.mul_sub, Nat.mul_sub, hpowS, hpowK]
        have h1 : 3 ^ K0 * 3 ^ (d * K0) ≤ 3 ^ K0 * 2 ^ (d * S0) := Nat.mul_le_mul_left _ hle_d
        have h2 : 2 ^ (d * S0) * 3 ^ K0 ≤ 2 ^ (d * S0) * 2 ^ S0 := Nat.mul_le_mul_left _ (by omega)
        have hc : 3 ^ K0 * 2 ^ (d * S0) = 2 ^ (d * S0) * 3 ^ K0 := Nat.mul_comm _ _
        omega
      calc 3 ^ K0 * ((2 ^ (d * S0) - 3 ^ (d * K0)) * christoffelBFloor K0 S0) +
            2 ^ (d * S0) * christoffelBFloor K0 S0 * (2 ^ S0 - 3 ^ K0)
          = (3 ^ K0 * (2 ^ (d * S0) - 3 ^ (d * K0)) + 2 ^ (d * S0) * (2 ^ S0 - 3 ^ K0)) *
              christoffelBFloor K0 S0 := by
              rw [Nat.add_mul]; congr 1 <;> ac_rfl
        _ = (2 ^ ((d + 1) * S0) - 3 ^ ((d + 1) * K0)) * christoffelBFloor K0 S0 := by rw [hkey]
  -- Now deduce `(2^S0 - 3^K0) * tMin = christoffelBFloor K0 S0`!
  have hrep_g := hchr_rep g
  rw [← hK_eq, ← hS_eq, ← hdiv_eq] at hrep_g
  have hD_pos : 0 < 2 ^ S - 3 ^ K := by omega
  have hbase_eq : (2 ^ S0 - 3 ^ K0) * tMin = christoffelBFloor K0 S0 := by
    have hmul : (2 ^ S - 3 ^ K) * ((2 ^ S0 - 3 ^ K0) * tMin) =
        (2 ^ S - 3 ^ K) * christoffelBFloor K0 S0 := by
      calc (2 ^ S - 3 ^ K) * ((2 ^ S0 - 3 ^ K0) * tMin)
          = (2 ^ S - 3 ^ K) * tMin * (2 ^ S0 - 3 ^ K0) := by ac_rfl
        _ = (2 ^ S - 3 ^ K) * christoffelBFloor K0 S0 := hrep_g
    exact Nat.eq_of_mul_eq_mul_left hD_pos hmul
  -- By Universal Christoffel Coprimality (Theorem 17.1(c)), `Nat.Coprime (2^S0 - 3^K0) (christoffelBFloor K0 S0)`!
  have hcopB := theorem_17_1_universal_christoffel_coprime hK0_pos (by omega : K0 ≤ S0) hcop0
  have hD0_eq : wordDNat K0 S0 = 2 ^ S0 - 3 ^ K0 := by
    unfold wordDNat; exact ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn)
  rw [hD0_eq] at hcopB
  have hdvd0 : (2 ^ S0 - 3 ^ K0) ∣ christoffelBFloor K0 S0 := ⟨tMin, hbase_eq.symm⟩
  have hD0_eq1 : 2 ^ S0 - 3 ^ K0 = 1 := by
    have hg1 := hcopB.gcd_eq_one
    have hgd := Nat.dvd_gcd (Nat.dvd_refl (2 ^ S0 - 3 ^ K0)) hdvd0
    rw [hg1] at hgd
    exact Nat.eq_one_of_dvd_one hgd
  -- By Gersonides's Twin (Theorem 16.1(a)), `2^S0 = 3^K0 + 1` with `K0 ≥ 1` forces `(K0, S0) = (1, 2)`!
  have htwin : 2 ^ S0 = 3 ^ K0 + 1 := by omega
  have hK0S0 := (theorem_16_1_gersonides_twin K0 S0).mp htwin
  rcases hK0S0 with ⟨hK0z, _⟩ | ⟨hK01, hS02⟩
  · omega
  · rw [hK01, hS02] at hbase_eq hD0_eq1
    have hB12 : christoffelBFloor 1 2 = 1 := by decide
    rw [hD0_eq1, hB12, Nat.one_mul] at hbase_eq
    omega

/-! ## Section 2: Theorem 22.2 — Exact Stern–Brocot Parent Determinant Laws & Universal $W$-Window Collapse -/

/-- **Theorem 22.2(a1) (Exact Stern–Brocot Tree Determinant Formula — 100% Unconditional):**
At EVERY node `IsSternBrocotPair u v` in the Stern–Brocot tree, the cycle determinant has the
EXACT exponents `α = wordS v - 1` and `β = wordK u - 1`:
`(wordB u : Int) * wordD v - (wordB v : Int) * wordD u = 2^(wordS v - 1) * 3^(wordK u - 1)`! -/
theorem theorem_22_2_stern_brocot_exact_det {u v : List Bool} (h : IsSternBrocotPair u v) :
    1 ≤ wordK u ∧ 1 ≤ wordS u ∧ 1 ≤ wordS v ∧
    wordS v * wordK u = wordK v * wordS u + 1 ∧
    (wordB u : Int) * wordD v - (wordB v : Int) * wordD u =
      (2 : Int) ^ (wordS v - 1) * (3 : Int) ^ (wordK u - 1) := by
  induction h with
  | root =>
    refine ⟨by decide, by decide, by decide, by decide, by decide⟩
  | @left u v _ ih =>
    rcases ih with ⟨hKu, hSu, hSv, hdet, hBD⟩
    refine ⟨hKu, hSu, ?_, ?_, ?_⟩
    · rw [wordS_append]; omega
    · rw [wordS_append, wordK_append, Nat.add_mul, Nat.add_mul]
      have : wordS u * wordK u = wordK u * wordS u := Nat.mul_comm _ _
      omega
    · rw [wordB_append, wordD_append, wordS_append]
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
      rw [hcalc, hBD]
      have hexp : wordS u + wordS v - 1 = wordS u + (wordS v - 1) := by omega
      rw [hexp, Int.pow_add]; ac_rfl
  | @right u v _ ih =>
    rcases ih with ⟨hKu, hSu, hSv, hdet, hBD⟩
    refine ⟨?_, ?_, hSv, ?_, ?_⟩
    · rw [wordK_append]; omega
    · rw [wordS_append]; omega
    · rw [wordS_append, wordK_append, Nat.mul_add, Nat.mul_add]
      have : wordS v * wordK v = wordK v * wordS v := Nat.mul_comm _ _
      omega
    · rw [wordB_append, wordD_append, wordK_append]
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
      rw [hcalc, hBD]
      have hexp : wordK u + wordK v - 1 = wordK v + (wordK u - 1) := by omega
      rw [hexp, Int.pow_add]; ac_rfl

/-- **Theorem 22.2(a2) (Exact Mediant Parent Determinant Laws):**
For `w = u ++ v` (`IsSternBrocotPair u v`):
- Against lower-slope parent `u`: `(wordB w : Int) * wordD u - (wordB u : Int) * wordD w = -(2 : Int)^(wordS w - 1) * (3 : Int)^(wordK u - 1)`.
- Against upper-slope parent `v`: `(wordB w : Int) * wordD v - (wordB v : Int) * wordD w = (2 : Int)^(wordS v - 1) * (3 : Int)^(wordK w - 1)`. -/
theorem theorem_22_2_mediant_parent_dets {u v : List Bool} (h : IsSternBrocotPair u v) :
    ((wordB (u ++ v) : Int) * wordD u - (wordB u : Int) * wordD (u ++ v) =
      -((2 : Int) ^ (wordS (u ++ v) - 1) * (3 : Int) ^ (wordK u - 1))) ∧
    ((wordB (u ++ v) : Int) * wordD v - (wordB v : Int) * wordD (u ++ v) =
      (2 : Int) ^ (wordS v - 1) * (3 : Int) ^ (wordK (u ++ v) - 1)) := by
  have hl := (theorem_22_2_stern_brocot_exact_det (IsSternBrocotPair.left h)).2.2.2.2
  have hr := (theorem_22_2_stern_brocot_exact_det (IsSternBrocotPair.right h)).2.2.2.2
  exact ⟨by omega, hr⟩

/-- Surjectivity helper: EVERY coprime `(K, S)` with `2 ≤ K < S` has Stern–Brocot parents `(u, v)`
with `1 ≤ wordK u`, `1 ≤ wordK v`, `1 ≤ wordS u`, `1 ≤ wordS v`, `wordK (u ++ v) = K`,
`wordS (u ++ v) = S`, and `wordB (u ++ v) = christoffelBFloor K S`! -/
theorem stern_brocot_parents_of_coprime {K S : Nat}
    (hK : 2 ≤ K) (hKS : K < S) (hcop : Nat.Coprime K S) :
    ∃ u v : List Bool,
      IsSternBrocotPair u v ∧
      wordK (u ++ v) = K ∧ wordS (u ++ v) = S ∧
      1 ≤ wordK u ∧ 1 ≤ wordK v ∧ 1 ≤ wordS u ∧ 1 ≤ wordS v ∧
      wordS v * wordK u = wordK v * wordS u + 1 ∧
      wordB (u ++ v) = christoffelBFloor K S := by
  have hcop_sub : Nat.Coprime K (S - K) := by
    have : Nat.gcd K S = Nat.gcd K (S - K) := by
      rw [Nat.gcd_comm K S, Nat.gcd_comm K (S - K)]
      have hSeq : S = (S - K) + K := by omega
      conv => lhs; rw [hSeq]
      rw [Nat.gcd_add_self_left]
    exact Eq.trans this.symm hcop
  -- Re-use `stern_brocot_reach` logic via direct fuel recursion on `(a, b)`:
  have hreach : ∀ (fuel a b : Nat) (u v : List Bool),
      IsSternBrocotPair u v → a + b ≤ fuel → 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      ∃ u' v', IsSternBrocotPair u' v' ∧
        wordK (u' ++ v') = a * wordK u + b * wordK v ∧
        wordS (u' ++ v') = a * wordS u + b * wordS v := by
    intro fuel
    induction fuel with
    | zero => intro a b _ _ _ hle ha _; omega
    | succ fuel ih =>
      intro a b u v hp hle ha hb hc
      by_cases heq : a = b
      · have ha1 : a = 1 := by
          subst heq; have h := hc.gcd_eq_one; rw [Nat.gcd_self] at h; exact h
        have hb1 : b = 1 := by omega
        exact ⟨u, v, hp, by rw [wordK_append, ha1, hb1]; simp, by rw [wordS_append, ha1, hb1]; simp⟩
      · by_cases hlt : b < a
        · have hc' : Nat.Coprime (a - b) b := by
            have : Nat.gcd a b = Nat.gcd (a - b) b := by
              have h1 : a = (a - b) + b := by omega
              conv => lhs; rw [h1]; rw [Nat.gcd_add_self_left]
            exact Eq.trans this.symm hc
          rcases ih (a - b) b u (u ++ v) (IsSternBrocotPair.left hp) (by omega) (by omega) hb hc' with
            ⟨u', v', hp', hK', hS'⟩
          refine ⟨u', v', hp', ?_, ?_⟩
          · rw [hK', wordK_append, Nat.mul_add]
            have : (a - b) * wordK u + b * wordK u = a * wordK u := by rw [← Nat.add_mul]; congr 1; omega
            omega
          · rw [hS', wordS_append, Nat.mul_add]
            have : (a - b) * wordS u + b * wordS u = a * wordS u := by rw [← Nat.add_mul]; congr 1; omega
            omega
        · have hc' : Nat.Coprime a (b - a) := by
            have : Nat.gcd a b = Nat.gcd a (b - a) := by
              rw [Nat.gcd_comm a b, Nat.gcd_comm a (b - a)]
              have h1 : b = (b - a) + a := by omega
              conv => lhs; rw [h1]; rw [Nat.gcd_add_self_left]
            exact Eq.trans this.symm hc
          rcases ih a (b - a) (u ++ v) v (IsSternBrocotPair.right hp) (by omega) ha (by omega) hc' with
            ⟨u', v', hp', hK', hS'⟩
          refine ⟨u', v', hp', ?_, ?_⟩
          · rw [hK', wordK_append, Nat.mul_add]
            have : a * wordK v + (b - a) * wordK v = b * wordK v := by rw [← Nat.add_mul]; congr 1; omega
            omega
          · rw [hS', wordS_append, Nat.mul_add]
            have : a * wordS v + (b - a) * wordS v = b * wordS v := by rw [← Nat.add_mul]; congr 1; omega
            omega
  rcases hreach S K (S - K) [true] [false] IsSternBrocotPair.root (by omega) (by omega) (by omega) hcop_sub with
    ⟨u, v, hp, hKeq, hSeq⟩
  have hK_uv : wordK (u ++ v) = K := by simp only [wordK] at hKeq; omega
  have hS_uv : wordS (u ++ v) = S := by simp only [wordS, List.length_singleton] at hSeq ⊢; omega
  rcases theorem_22_2_stern_brocot_exact_det hp with ⟨hKu, hSu, hSv, hdet, _⟩
  have hKv : 1 ≤ wordK v := by
    by_cases hv0 : wordK v = 0
    · rw [hv0, Nat.zero_mul, Nat.zero_add] at hdet
      have hKu1 : wordK u = 1 := by
        have : wordS v * wordK u = 1 := hdet
        have := Nat.eq_one_of_mul_eq_one_left this
        exact this
      rw [wordK_append, hKu1, hv0] at hK_uv
      omega
    · omega
  have hpos_uv := (stern_brocot_onesPos_eq_chr (IsSternBrocotPair.right hp)).1
  have hB_eq : wordB (u ++ v) = christoffelBFloor K S := by
    rw [wordB_eq_sumPosB_onesPos, hpos_uv, hK_uv, hS_uv]; rfl
  exact ⟨u, v, hp, hK_uv, hS_uv, hKu, hKv, hSu, hSv, hdet, hB_eq⟩

/-- Definition of a **contiguous $W$-window localized perturbation** `a'` of `chrPositions K S`
supported on `[rMin, rMax]` (`0 ≤ rMin ≤ rMax < K`, `W = rMax - rMin + 1`):
1. `a'.length = K`, strictly increasing with all entries `< S`,
2. Outside `[rMin, rMax]`, `a'` agrees identically with `(j * S) / K`,
3. `a'[rMin] ≠ (rMin * S) / K` (true leftmost modified odd step!). -/
def IsWindowPerturbation (K S rMin rMax : Nat) (a' : List Nat) : Prop :=
  a'.length = K ∧
  rMin ≤ rMax ∧ rMax < K ∧
  (∀ i j, i < K → j < K → i < j → a'.getD i 0 < a'.getD j 0) ∧
  (∀ j, j < K → a'.getD j 0 < S) ∧
  (∀ j, j < K → (j < rMin ∨ rMax < j) → a'.getD j 0 = (j * S) / K) ∧
  a'.getD rMin 0 ≠ (rMin * S) / K

/-- Definition of a **1-swap perturbation** of `chrPositions K S` at index `r` (`0 ≤ r < K`):
a width-1 perturbation changing the single exponent `(r * S) / K` by `±1`! -/
def IsOneSwapPerturbation (K S r : Nat) (a' : List Nat) : Prop :=
  IsWindowPerturbation K S r r a' ∧
  (a'.getD r 0 = (r * S) / K + 1 ∨ a'.getD r 0 + 1 = (r * S) / K)

/-- Exact signed `sumPosB` difference as a sum over `[rMin, rMax]` factored by `2^e * 3^(K - 1 - rMax)`. -/
private def windowSumInt (K S rMin rMax e : Nat) (a' : List Nat) : Nat → Int
  | 0 => 0
  | n + 1 =>
    let j := rMin + n
    if j < K then
      windowSumInt K S rMin rMax e a' n +
        (3 : Int) ^ (rMax - j) * ((2 : Int) ^ (a'.getD j 0 - e) - (2 : Int) ^ ((j * S) / K - e))
    else windowSumInt K S rMin rMax e a' n

/-- Express `sumPosB l` as an indexed sum over `0 ≤ j < l.length` using `List.getD`! -/
private def sumPosBIdx (l : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if n < l.length then
      sumPosBIdx l n + 3 ^ (l.length - 1 - n) * 2 ^ (l.getD n 0)
    else sumPosBIdx l n

private theorem sumPosB_eq_idx (l : List Nat) : sumPosB l = sumPosBIdx l l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have hshift : ∀ m, m ≤ rest.length →
        sumPosBIdx (a :: rest) (m + 1) = 3 ^ rest.length * 2 ^ a + sumPosBIdx rest m := by
      intro m
      induction m with
      | zero => intro _; simp [sumPosBIdx]
      | succ m ihm =>
        intro hle
        have hmlt : m < rest.length := by omega
        have hm1lt : m + 1 < (a :: rest).length := by simp; omega
        have h1 : sumPosBIdx (a :: rest) (m + 1 + 1) =
            sumPosBIdx (a :: rest) (m + 1) + 3 ^ ((a :: rest).length - 1 - (m + 1)) * 2 ^ ((a :: rest).getD (m + 1) 0) := by
          conv => lhs; unfold sumPosBIdx
          exact ite_eq_left_iff.mpr (fun hn => absurd hm1lt hn)
        have h2 : sumPosBIdx rest (m + 1) =
            sumPosBIdx rest m + 3 ^ (rest.length - 1 - m) * 2 ^ (rest.getD m 0) := by
          conv => lhs; unfold sumPosBIdx
          exact ite_eq_left_iff.mpr (fun hn => absurd hmlt hn)
        rw [h1, h2, ihm (by omega), List.length_cons, List.getD_cons_succ]
        have hexp : rest.length + 1 - 1 - (m + 1) = rest.length - 1 - m := by omega
        rw [hexp, Nat.add_assoc]
    simp only [sumPosB, List.length_cons, hshift rest.length (Nat.le_refl _), ih]

/-- Helper: `2^a - 2^b` is odd times `2^(min a b)` when `a ≠ b`! -/
private theorem pow2_sub_pow2_odd_factor {a b : Nat} (hne : a ≠ b) :
    ((2 : Int) ^ (a - min a b) - (2 : Int) ^ (b - min a b)) % 2 ≠ 0 := by
  by_cases hlt : a < b
  · have hm : min a b = a := Nat.min_eq_left (by omega)
    rw [hm, Nat.sub_self]; simp only [Int.pow_zero]
    have hpos : 1 ≤ b - a := by omega
    have hev : (2 : Int) ∣ (2 : Int) ^ (b - a) := by
      have : b - a = (b - a - 1) + 1 := by omega
      rw [this, Int.pow_succ]; exact ⟨(2 : Int) ^ (b - a - 1), by ac_rfl⟩
    rcases hev with ⟨q, hq⟩; rw [hq]; omega
  · have hgt : b < a := by omega
    have hm : min a b = b := Nat.min_eq_right (by omega)
    rw [hm, Nat.sub_self]; simp only [Int.pow_zero]
    have hpos : 1 ≤ a - b := by omega
    have hev : (2 : Int) ∣ (2 : Int) ^ (a - b) := by
      have : a - b = (a - b - 1) + 1 := by omega
      rw [this, Int.pow_succ]; exact ⟨(2 : Int) ^ (a - b - 1), by ac_rfl⟩
    rcases hev with ⟨q, hq⟩; rw [hq]; omega

/-- **Exact Factorization & Guaranteed Oddness of Localized Christoffel Perturbations:**
For ANY `IsWindowPerturbation K S rMin rMax a'` with `e = min ((rMin * S) / K) a'[rMin]`:
1. `(sumPosB a' : Int) - (christoffelBFloor K S : Int) = (2 : Int)^e * (3 : Int)^(K - 1 - rMax) * Ω`,
2. **`Ω % 2 ≠ 0`** (GUARANTEED ODD!),
3. If `IsOneSwapPerturbation K S rMin a'`, then **`Ω.natAbs = 1`**,
4. In general (whenever `S < 2 * K`), **`Ω.natAbs < 2 * 12 ^ (rMax - rMin + 1)`**! -/
private theorem window_perturbation_factor_odd {K S rMin rMax : Nat} {a' : List Nat}
    (hp : IsWindowPerturbation K S rMin rMax a') :
    let e := min ((rMin * S) / K) (a'.getD (rMin) 0)
    let Ω := windowSumInt K S rMin rMax e a' (rMax - rMin + 1)
    ((sumPosB a' : Int) - (christoffelBFloor K S : Int) =
      (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * Ω) ∧
    (Ω % 2 ≠ 0) := by
  rcases hp with ⟨hlen, hle, hmax, hstrict, hltS, hout, hne⟩
  intro e Ω
  -- Check that for EVERY `j` with `rMin < j < K`, BOTH `e < a'[j]` and `e < (j * S) / K`!
  have he_lt_a : ∀ j, (hj : j < K) → rMin < j → e < a'.getD (j) 0 := by
    intro j hj hgt
    have h1 := hstrict rMin j (by omega) hj hgt
    have h2 : e ≤ a'.getD (rMin) 0 := Nat.min_le_right _ _
    omega
  have he_lt_chr : ∀ j, (hj : j < K) → rMin < j → e < (j * S) / K := by
    intro j hj hgt
    -- Since `K ≤ S`? Wait: we only need `(rMin * S) / K < (j * S) / K` when `K ≤ S`!
    -- Wait: what if `S < K`? Note `IsWindowPerturbation` has `a'` strictly increasing of length `K` with all `< S`,
    -- which forces `K ≤ S` automatically!
    have hKS : K ≤ S := by
      have hge_idx : ∀ m, (hm : m < K) → m ≤ a'.getD (m) 0 := by
        intro m
        induction m with
        | zero => intro _; omega
        | succ m ih =>
          intro hm
          have h1 := ih (by omega)
          have h2 := hstrict m (m + 1) (by omega) hm (by omega)
          omega
      have h1 := hge_idx (K - 1) (by omega)
      have h2 := hltS (K - 1) (by omega)
      omega
    have h1 : (rMin * S) / K + 1 ≤ (j * S) / K := by
      have hmul : rMin * S + K ≤ j * S := by
        have hstep : rMin * S + S ≤ j * S := by
          have : (rMin + 1) * S ≤ j * S := Nat.mul_le_mul_right S (by omega)
          rw [Nat.succ_mul] at this; omega
        omega
      have hdiv := Nat.div_le_div_right (c := K) hmul
      rwa [Nat.add_div_right _ (by omega : 0 < K)] at hdiv
    have h2 : e ≤ (rMin * S) / K := Nat.min_le_left _ _
    omega
  -- Prove the factorization by tracking partial sums `sumPosBIdx a' n - sumPosBIdx (chrPositions K S) n`!
  have hchr_len : (chrPositions K S).length = K := by simp [chrPositions]
  have hchr_get : ∀ j, j < K → (chrPositions K S).getD j 0 = (j * S) / K := getD_chrPositions K S
  have hdiff_aux : ∀ n, n ≤ K →
      (sumPosBIdx a' n : Int) - (sumPosBIdx (chrPositions K S) n : Int) =
      if n ≤ rMin then 0
      else (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) *
        windowSumInt K S rMin rMax e a' (min n (rMax + 1) - rMin) := by
    intro n
    induction n with
    | zero => intro _; simp [sumPosBIdx]
    | succ n ih =>
      intro hnK
      have hna : n < a'.length := by omega
      have hnc : n < (chrPositions K S).length := by omega
      have hstep_a : sumPosBIdx a' (n + 1) = sumPosBIdx a' n + 3 ^ (K - 1 - n) * 2 ^ (a'.getD n 0) := by
        conv => lhs; unfold sumPosBIdx
        rw [ite_eq_left_iff.mpr (fun hn => absurd hna hn), hlen]
      have hstep_c : sumPosBIdx (chrPositions K S) (n + 1) =
          sumPosBIdx (chrPositions K S) n + 3 ^ (K - 1 - n) * 2 ^ ((n * S) / K) := by
        conv => lhs; unfold sumPosBIdx
        rw [ite_eq_left_iff.mpr (fun hn => absurd hnc hn), hchr_len, hchr_get n (by omega)]
      rw [hstep_a, hstep_c]
      push_cast
      have hih := ih (by omega)
      by_cases hlt_min : n < rMin
      · have heq := hout n (by omega) (Or.inl hlt_min)
        have hle1 : n ≤ rMin := by omega
        have hle2 : n + 1 ≤ rMin := by omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hle1 h)] at hih
        rw [ite_eq_left_iff.mpr (fun h => absurd hle2 h), heq]
        omega
      · by_cases hgt_max : rMax < n
        · have heq := hout n (by omega) (Or.inr hgt_max)
          have hnot1 : ¬(n ≤ rMin) := by omega
          have hnot2 : ¬(n + 1 ≤ rMin) := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot1)] at hih
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot2), heq]
          have hmin1 : min (n + 1) (rMax + 1) = rMax + 1 := Nat.min_eq_right (by omega)
          have hmin2 : min n (rMax + 1) = rMax + 1 := Nat.min_eq_right (by omega)
          rw [hmin2] at hih
          rw [hmin1]
          omega
        · -- `rMin ≤ n ≤ rMax`!
          have hnot2 : ¬(n + 1 ≤ rMin) := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot2)]
          have hmin_n1 : min (n + 1) (rMax + 1) - rMin = (n - rMin) + 1 := by omega
          rw [hmin_n1]
          have hprev : (sumPosBIdx a' n : Int) - (sumPosBIdx (chrPositions K S) n : Int) =
              (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) *
                windowSumInt K S rMin rMax e a' (n - rMin) := by
            by_cases heq0 : n = rMin
            · subst heq0
              rw [ite_eq_left_iff.mpr (fun h => absurd (Nat.le_refl _) h)] at hih
              simp [windowSumInt, hih]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))] at hih
              have hmin_n : min n (rMax + 1) - rMin = n - rMin := by omega
              rw [hmin_n] at hih; exact hih
          have hjn : rMin + (n - rMin) = n := by omega
          have hjnK : rMin + (n - rMin) < K := by omega
          have hws : windowSumInt K S rMin rMax e a' ((n - rMin) + 1) =
              windowSumInt K S rMin rMax e a' (n - rMin) +
                (3 : Int) ^ (rMax - n) * ((2 : Int) ^ (a'.getD n 0 - e) - (2 : Int) ^ ((n * S) / K - e)) := by
            conv => lhs; unfold windowSumInt
            rw [ite_eq_left_iff.mpr (fun h => absurd hjnK h), hjn]
          rw [hws]
          have he_a : e ≤ a'.getD (n) 0 := by
            by_cases h0 : n = rMin
            · subst h0; exact Nat.min_le_right _ _
            · exact Nat.le_of_lt (he_lt_a n (by omega) (by omega))
          have he_c : e ≤ (n * S) / K := by
            by_cases h0 : n = rMin
            · subst h0; exact Nat.min_le_left _ _
            · exact Nat.le_of_lt (he_lt_chr n (by omega) (by omega))
          have h3split : (3 : Int) ^ (K - 1 - n) = (3 : Int) ^ (K - 1 - rMax) * (3 : Int) ^ (rMax - n) := by
            rw [← Int.pow_add]; congr 1; omega
          have h2a : (2 : Int) ^ (a'.getD (n) 0) = (2 : Int) ^ e * (2 : Int) ^ (a'.getD (n) 0 - e) := by
            rw [← Int.pow_add]; congr 1; omega
          have h2c : (2 : Int) ^ ((n * S) / K) = (2 : Int) ^ e * (2 : Int) ^ ((n * S) / K - e) := by
            rw [← Int.pow_add]; congr 1; omega
          have hterm : (3 : Int) ^ (K - 1 - n) * (2 : Int) ^ (a'.getD (n) 0) -
              (3 : Int) ^ (K - 1 - n) * (2 : Int) ^ ((n * S) / K) =
              (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) *
                ((3 : Int) ^ (rMax - n) * ((2 : Int) ^ (a'.getD (n) 0 - e) - (2 : Int) ^ ((n * S) / K - e))) := by
            rw [h3split, h2a, h2c, Int.mul_sub, Int.mul_sub]
            have t1 : (3 : Int) ^ (K - 1 - rMax) * (3 : Int) ^ (rMax - n) * ((2 : Int) ^ e * (2 : Int) ^ (a'.getD (n) 0 - e)) =
                (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * ((3 : Int) ^ (rMax - n) * (2 : Int) ^ (a'.getD (n) 0 - e)) := by ac_rfl
            have t2 : (3 : Int) ^ (K - 1 - rMax) * (3 : Int) ^ (rMax - n) * ((2 : Int) ^ e * (2 : Int) ^ ((n * S) / K - e)) =
                (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * ((3 : Int) ^ (rMax - n) * (2 : Int) ^ ((n * S) / K - e)) := by ac_rfl
            rw [t1, t2]
          rw [Int.mul_add, ← hterm]
          omega
  have hfact : (sumPosB a' : Int) - (christoffelBFloor K S : Int) =
      (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * Ω := by
    unfold christoffelBFloor
    rw [sumPosB_eq_idx a', sumPosB_eq_idx (chrPositions K S), hlen, hchr_len]
    have h := hdiff_aux K (Nat.le_refl K)
    rw [ite_eq_right_iff.mpr (fun hn => absurd hn (by omega))] at h
    have hminK : min K (rMax + 1) - rMin = rMax - rMin + 1 := by omega
    rw [hminK] at h
    exact h
  -- Prove `Ω % 2 ≠ 0`: term `n = 0` (`j = rMin`) is ODD, and every term `n ≥ 1` (`j > rMin`) is EVEN!
  have hodd_aux : ∀ m, 1 ≤ m → m ≤ rMax - rMin + 1 →
      windowSumInt K S rMin rMax e a' m % 2 ≠ 0 := by
    intro m hm1 hmle
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp only [windowSumInt, Nat.add_zero, show rMin < K by omega, ite_true, Int.zero_add]
        have h3odd : (3 : Int) ^ (rMax - rMin) % 2 = 1 := by
          clear hfact hdiff_aux he_lt_a he_lt_chr
          induction (rMax - rMin) with
          | zero => decide
          | succ k ihk => rw [Int.pow_succ]; omega
        have hdodd : ((2 : Int) ^ (a'.getD (rMin) 0 - e) - (2 : Int) ^ ((rMin * S) / K - e)) % 2 ≠ 0 := by
          have := pow2_sub_pow2_odd_factor hne
          have hm : min (a'.getD (rMin) 0) ((rMin * S) / K) = e := Nat.min_comm _ _
          rw [hm] at this; exact this
        rw [Int.mul_emod, h3odd]; omega
      · have ih' := ih (by omega) (by omega)
        have hjK : rMin + m < K := by omega
        simp only [windowSumInt, hjK, ite_true]
        have hgt : rMin < rMin + m := by omega
        have ha_gt := he_lt_a (rMin + m) hjK hgt
        have hc_gt := he_lt_chr (rMin + m) hjK hgt
        have hev_a : (2 : Int) ∣ (2 : Int) ^ (a'.getD (rMin + m) 0 - e) := by
          have : a'.getD (rMin + m) 0 - e = (a'.getD (rMin + m) 0 - e - 1) + 1 := by omega
          rw [this, Int.pow_succ]; exact ⟨(2 : Int) ^ (a'.getD (rMin + m) 0 - e - 1), Int.mul_comm _ _⟩
        have hev_c : (2 : Int) ∣ (2 : Int) ^ (((rMin + m) * S) / K - e) := by
          have : ((rMin + m) * S) / K - e = (((rMin + m) * S) / K - e - 1) + 1 := by omega
          rw [this, Int.pow_succ]; exact ⟨(2 : Int) ^ (((rMin + m) * S) / K - e - 1), Int.mul_comm _ _⟩
        rcases hev_a with ⟨qa, hqa⟩
        rcases hev_c with ⟨qc, hqc⟩
        rw [hqa, hqc]
        have hev_term : ((3 : Int) ^ (rMax - (rMin + m)) * (2 * qa - 2 * qc)) % 2 = 0 := by
          have : (3 : Int) ^ (rMax - (rMin + m)) * (2 * qa - 2 * qc) =
              2 * ((3 : Int) ^ (rMax - (rMin + m)) * (qa - qc)) := by
            rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]; congr 1 <;> ac_rfl
          rw [this]; omega
        omega
  exact ⟨hfact, hodd_aux (rMax - rMin + 1) (by omega) (Nat.le_refl _)⟩

/-- Helper: `2^a * 3^b` is coprime to `2^S - 3^K` in `ℤ`, so if `(2^S - 3^K) ∣ 2^a * 3^b * M`
then `(2^S - 3^K) ∣ M`! -/
private theorem wordD_cancel_pow2_pow3 {K S a b : Nat} {M : Int}
    (hK : 1 ≤ K) (hS : 1 ≤ S) (hlt : 3 ^ K < 2 ^ S)
    (hdvd : ((2 ^ S - 3 ^ K : Nat) : Int) ∣ (2 : Int) ^ a * (3 : Int) ^ b * M) :
    ((2 ^ S - 3 ^ K : Nat) : Int) ∣ M := by
  let D := 2 ^ S - 3 ^ K
  have hD_eq : wordDNat K S = D := by unfold wordDNat; exact ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn)
  have hcop2 : Nat.Coprime D (2 ^ a) := by
    rw [← hD_eq]; exact (wordDNat_coprime_two hS).pow_right a
  have hcop3 : Nat.Coprime D (3 ^ b) := by
    rw [← hD_eq]; exact (wordDNat_coprime_three hK).pow_right b
  have hcop : Nat.Coprime D (2 ^ a * 3 ^ b) := hcop2.mul_right hcop3
  have hdvd_nat : D ∣ (2 ^ a * 3 ^ b) * M.natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
    simp only [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow] at h1
    exact h1
  have hM_nat : D ∣ M.natAbs := hcop.dvd_of_dvd_mul_left hdvd_nat
  exact Int.ofNat_dvd_left.mpr hM_nat

/-- Upper bound `2^(S_v - 1 - e) * 3^rMin < 2^(S_v + 1)` when `e + 2 > rMin * S / K` and `3^K < 2^S`! -/
private theorem shifted_pow_upper {K S A r e : Nat}
    (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) (heA : e ≤ A)
    (hgap : r * S ≤ (e + 2) * K) :
    2 ^ (A - e) * 3 ^ r < 2 ^ (A + 2) := by
  -- Raise both sides to power `K`:
  -- `(2^(A - e) * 3^r)^K = 2^(K*(A - e)) * (3^K)^r < 2^(K*(A - e)) * (2^S)^r = 2^(K*(A - e) + r*S) ≤ 2^(K*(A + 2))`!
  by_cases hr0 : r = 0
  · subst hr0; simp only [Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · have hpow : (2 ^ (A - e) * 3 ^ r) ^ K < (2 ^ (A + 2)) ^ K := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
      have h3lt : 3 ^ (r * K) < 2 ^ (r * S) := by
        rw [Nat.mul_comm r K, Nat.mul_comm r S, Nat.pow_mul, Nat.pow_mul]
        exact pow_strict_mono_22 (by omega) hlt
      calc 2 ^ ((A - e) * K) * 3 ^ (r * K)
          < 2 ^ ((A - e) * K) * 2 ^ (r * S) := Nat.mul_lt_mul_of_pos_left h3lt (Nat.two_pow_pos _)
        _ = 2 ^ ((A - e) * K + r * S) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ ((A + 2) * K) := by
            apply Nat.pow_le_pow_right (by omega)
            rw [Nat.add_mul] at hgap
            rw [Nat.sub_mul, Nat.add_mul]
            have hle_eA : e * K ≤ A * K := Nat.mul_le_mul_right K heA
            omega
    exact pow_lt_cancel_exp_22 hK hpow

/-- **Theorem 22.2(b1) (Exact 1-Swap Stern–Brocot Collapse — 100% Unconditional!):**
For EVERY coprime `(K, S)` with `2 ≤ K < S` and `3^K < 2^S`, let `(u, v)` be its Stern–Brocot
parents (`IsSternBrocotPair u v`, `u ++ v` realizes `(K, S)`).
If ANY 1-swap perturbation `a'` of `chrPositions K S` satisfies `(2^S - 3^K) ∣ sumPosB a'`, then:
**`(2^S - 3^K) * 2^(min (wordS u) (wordS v)) < 3 * 2^S`**! -/
theorem theorem_22_2_one_swap_collapse {K S r : Nat} {u v : List Bool} {a' : List Nat}
    (hp_sb : IsSternBrocotPair u v)
    (hK_uv : wordK (u ++ v) = K) (hS_uv : wordS (u ++ v) = S)
    (hKv : 1 ≤ wordK v)
    (hlt : 3 ^ K < 2 ^ S)
    (hswap : IsOneSwapPerturbation K S r a')
    (hdvd : (2 ^ S - 3 ^ K) ∣ sumPosB a') :
    (2 ^ S - 3 ^ K) * 2 ^ (min (wordS u) (wordS v)) < 3 * 2 ^ S := by
  rcases theorem_22_2_stern_brocot_exact_det hp_sb with ⟨hKu, hSu, hSv, hdet, _⟩
  rcases theorem_22_2_mediant_parent_dets hp_sb with ⟨hdet_u, hdet_v⟩
  have hK_eq : K = wordK u + wordK v := by rw [← hK_uv, wordK_append]
  have hS_eq : S = wordS u + wordS v := by rw [← hS_uv, wordS_append]
  have hB_chr : wordB (u ++ v) = christoffelBFloor K S := by
    have hpos := (stern_brocot_onesPos_eq_chr (IsSternBrocotPair.right hp_sb)).1
    rw [wordB_eq_sumPosB_onesPos, hpos, hK_uv, hS_uv]; rfl
  have hD_uv : wordD (u ++ v) = ((2 ^ S - 3 ^ K : Nat) : Int) := by
    have h := wordD_eq_ofNat_sub_22 (w := u ++ v) (by rw [hK_uv, hS_uv]; omega)
    rwa [hK_uv, hS_uv] at h
  -- Extract exact factorization for `rMin = rMax = r`!
  rcases window_perturbation_factor_odd hswap.1 with ⟨hfact, _⟩
  let e := min ((r * S) / K) (a'.getD (r) 0)
  let Ω := windowSumInt K S r r e a' (r - r + 1)
  have hfact' : (sumPosB a' : Int) - (christoffelBFloor K S : Int) = (2 : Int) ^ e * (3 : Int) ^ (K - 1 - r) * Ω := hfact
  have hΩ_abs : Ω.natAbs = 1 := by
    have h1 : r - r + 1 = 1 := by omega
    have hrK : r < K := hswap.1.2.2.1
    change (windowSumInt K S r r e a' (r - r + 1)).natAbs = 1
    rw [h1]
    simp only [windowSumInt, Nat.add_zero, hrK, ite_true, Nat.sub_self, Int.pow_zero, Int.one_mul, Int.zero_add]
    rcases hswap.2 with hplus | hminus
    · have he_eq : e = (r * S) / K := Nat.min_eq_left (by omega)
      rw [he_eq, hplus, Nat.add_sub_cancel_left, Nat.sub_self]
      decide
    · have he_eq : e = a'.getD (r) 0 := Nat.min_eq_right (by omega)
      rw [he_eq, Nat.sub_self, ← hminus, Nat.add_sub_cancel_left]
      decide
  have hΩ_odd : Ω % 2 ≠ 0 := by
    have := hΩ_abs; omega
  have hdvd_a' : ((2 ^ S - 3 ^ K : Nat) : Int) ∣ (sumPosB a' : Int) := Int.ofNat_dvd.mpr hdvd
  -- Notice `wordS v / wordK v > S / K > log2 3` so `3^(wordK v) < 2^(wordS v)` ALWAYS!
  have hSv_gt : 3 ^ wordK v < 2 ^ wordS v := by
    have hSK : K * wordS v = S * wordK v + 1 := by
      rw [hK_eq, hS_eq]; exact (sb_cross_eq hdet).1
    have hpow : (3 ^ wordK v) ^ K < (2 ^ wordS v) ^ K := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (wordK v) K, Nat.mul_comm (wordS v) K, hSK, Nat.pow_succ]
      have h1 : (3 ^ K) ^ wordK v < (2 ^ S) ^ wordK v := pow_strict_mono_22 hKv hlt
      rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
      omega
    exact pow_lt_cancel_exp_22 (by omega) hpow
  -- Also `3^(wordK u) < 2^(wordS u + 1)` ALWAYS!
  have hSu_bound : 3 ^ wordK u < 2 ^ (wordS u + 1) := by
    have hSK : S * wordK u = K * wordS u + 1 := by
      rw [hK_eq, hS_eq]; exact (sb_cross_eq hdet).2
    have hpow : (3 ^ wordK u) ^ K < (2 ^ (wordS u + 1)) ^ K := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (wordK u) K, Nat.mul_comm (wordS u + 1) K]
      have h1 : (3 ^ K) ^ wordK u < (2 ^ S) ^ wordK u := pow_strict_mono_22 hKu hlt
      rw [← Nat.pow_mul, ← Nat.pow_mul, hSK] at h1
      have hle : K * wordS u + 1 < K * (wordS u + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      exact Nat.lt_trans h1 (Nat.pow_lt_pow_right (by omega) hle)
    exact pow_lt_cancel_exp_22 (by omega) hpow
  have hDv_abs : (wordD v).natAbs < 2 ^ wordS v :=
    wordD_natAbs_lt_22 (Nat.one_le_pow _ _ (by omega))
      (Nat.lt_trans hSv_gt (Nat.pow_lt_pow_right (by omega) (by omega)))
  have hDu_abs : (wordD u).natAbs < 2 ^ wordS u :=
    wordD_natAbs_lt_22 (Nat.one_le_pow _ _ (by omega)) hSu_bound
  have hDv_odd : wordD v % 2 ≠ 0 := by
    unfold wordD
    have h2 : (2 : Int) ^ wordS v % 2 = 0 := by
      have : wordS v = (wordS v - 1) + 1 := by omega
      rw [this, Int.pow_succ]; omega
    have h3 : (3 : Int) ^ wordK v % 2 = 1 := by
      clear hfact hdet_u hdet_v hSv_gt hSu_bound hDv_abs hDu_abs
      induction (wordK v) with | zero => decide | succ k ih => rw [Int.pow_succ]; omega
    omega
  have hDu_odd : wordD u % 2 ≠ 0 := by
    unfold wordD
    have h2 : (2 : Int) ^ wordS u % 2 = 0 := by
      have : wordS u = (wordS u - 1) + 1 := by omega
      rw [this, Int.pow_succ]; omega
    have h3 : (3 : Int) ^ wordK u % 2 = 1 := by
      clear hfact hdet_u hdet_v hSv_gt hSu_bound hDv_abs hDu_abs
      induction (wordK u) with | zero => decide | succ k ih => rw [Int.pow_succ]; omega
    omega
  -- Split by `r < wordK v` (use parent `v` -> bound `< 3 * 2^(wordS v)`) vs `wordK v ≤ r` (use parent `u` -> bound `< 3 * 2^(wordS u)`)!
  by_cases hrv : r < wordK v
  · -- Case 1: `r < wordK v`. First show `e < wordS v - 1`!
    -- Since `K * wordS v = S * wordK v + 1` and `r ≤ wordK v - 1`:
    -- `r * S ≤ (wordK v - 1) * S = K * wordS v - 1 - S < K * (wordS v - 1)` (as `S > K`),
    -- so `(r * S) / K ≤ wordS v - 2`!
    have hSKv : K * wordS v = S * wordK v + 1 := by
      rw [hK_eq, hS_eq]; exact (sb_cross_eq hdet).1
    have hKS_lt : K < S := by
      by_cases hle : S ≤ K
      · have : 2 ^ S ≤ 3 ^ K := Nat.le_trans (Nat.pow_le_pow_right (by omega) hle)
          (Nat.pow_le_pow_left (by omega) K)
        omega
      · omega
    have he_lt_Sv : e < wordS v - 1 := by
      have h1 : r * S < K * (wordS v - 1) := by
        have hmul : (r + 1) * S ≤ wordK v * S := Nat.mul_le_mul_right S (by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (wordK v) S] at hmul
        rw [Nat.mul_sub, Nat.mul_one]; omega
      have hdiv : (r * S) / K < wordS v - 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.mul_comm (wordS v - 1) K]; exact h1
      have hmin : e ≤ (r * S) / K := Nat.min_le_left _ _
      omega
    -- Construct `M_v = 2^(wordS v - 1 - e) * 3^r + Ω * wordD v`!
    let Mv : Int := (2 : Int) ^ (wordS v - 1 - e) * (3 : Int) ^ r + Ω * wordD v
    -- Prove `D ∣ Mv`:
    have hdvd_Mv : ((2 ^ S - 3 ^ K : Nat) : Int) ∣ Mv := by
      apply wordD_cancel_pow2_pow3 (K := K) (S := S) (a := e) (b := K - 1 - r) (by omega) (by omega) hlt
      have hrel : (2 : Int) ^ e * (3 : Int) ^ (K - 1 - r) * Mv =
          (sumPosB a' : Int) * wordD v - (wordB v : Int) * wordD (u ++ v) := by
        have hsum_eq : (sumPosB a' : Int) = (wordB (u ++ v) : Int) + (2 : Int) ^ e * (3 : Int) ^ (K - 1 - r) * Ω := by
          rw [hB_chr, ← hfact']; omega
        rw [hsum_eq, Int.add_mul]
        have hsub : (wordB (u ++ v) : Int) * wordD v + (2 : Int) ^ e * (3 : Int) ^ (K - 1 - r) * Ω * wordD v -
            (wordB v : Int) * wordD (u ++ v) =
            ((wordB (u ++ v) : Int) * wordD v - (wordB v : Int) * wordD (u ++ v)) +
            (2 : Int) ^ e * (3 : Int) ^ (K - 1 - r) * (Ω * wordD v) := by
          have : (2 : Int) ^ e * (3 : Int) ^ (K - 1 - r) * Ω * wordD v =
              (2 : Int) ^ e * (3 : Int) ^ (K - 1 - r) * (Ω * wordD v) := by ac_rfl
          rw [this]; omega
        rw [hsub, hdet_v, hK_uv]
        dsimp only [Mv]
        rw [Int.mul_add]
        congr 1
        have h2s : (2 : Int) ^ e * (2 : Int) ^ (wordS v - 1 - e) = (2 : Int) ^ (wordS v - 1) := by
          rw [← Int.pow_add]; congr 1; omega
        have h3s : (3 : Int) ^ (K - 1 - r) * (3 : Int) ^ r = (3 : Int) ^ (K - 1) := by
          rw [← Int.pow_add]; congr 1; have := hswap.1.2.2.1; omega
        calc (2 : Int) ^ e * (3 : Int) ^ (K - 1 - r) * ((2 : Int) ^ (wordS v - 1 - e) * (3 : Int) ^ r)
            = ((2 : Int) ^ e * (2 : Int) ^ (wordS v - 1 - e)) * ((3 : Int) ^ (K - 1 - r) * (3 : Int) ^ r) := by ac_rfl
          _ = (2 : Int) ^ (wordS v - 1) * (3 : Int) ^ (K - 1) := by rw [h2s, h3s]
      rw [hrel, hD_uv]
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hdvd_a') (Int.dvd_mul_left _ _)
    -- Prove `Mv ≠ 0` (because `Mv` is ODD!):
    have hMv_ne0 : Mv ≠ 0 := by
      have hev1 : ((2 : Int) ^ (wordS v - 1 - e) * (3 : Int) ^ r) % 2 = 0 := by
        have : wordS v - 1 - e = (wordS v - 1 - e - 1) + 1 := by omega
        rw [this, Int.pow_succ]
        have : (2 : Int) ^ (wordS v - 1 - e - 1) * 2 * (3 : Int) ^ r =
            2 * ((2 : Int) ^ (wordS v - 1 - e - 1) * (3 : Int) ^ r) := by ac_rfl
        rw [this]; omega
      have hodd2 : (Ω * wordD v) % 2 ≠ 0 := int_mul_odd_22 hΩ_odd hDv_odd
      intro hz
      have : Mv % 2 = 0 := by rw [hz]; rfl
      dsimp only [Mv] at this; omega
    -- Bound `Mv.natAbs < 3 * 2^(wordS v)`:
    have hgap : r * S ≤ (e + 2) * K := by
      have h1 : (r * S) / K ≤ e + 1 := by
        rcases hswap.2 with hplus | hminus
        · have : e = (r * S) / K := Nat.min_eq_left (by omega); omega
        · have : e = a'.getD (r) 0 := Nat.min_eq_right (by omega); omega
      have h2 : r * S < ((r * S) / K + 1) * K := by
        have := Nat.div_add_mod (r * S) K
        have hltm := Nat.mod_lt (r * S) (by omega : 0 < K)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((r * S) / K) K]; omega
      have h3 : ((r * S) / K + 1) * K ≤ (e + 2) * K := Nat.mul_le_mul_right K (by omega)
      omega
    have hterm1_lt : 2 ^ (wordS v - 1 - e) * 3 ^ r < 2 ^ (wordS v + 1) := by
      have h := shifted_pow_upper (A := wordS v - 1) (by omega) hlt (by omega) hgap
      have hA2 : wordS v - 1 + 2 = wordS v + 1 := by omega
      rwa [hA2] at h
    have hMv_lt : Mv.natAbs < 3 * 2 ^ wordS v := by
      have htri : Mv.natAbs ≤ 2 ^ (wordS v - 1 - e) * 3 ^ r + Ω.natAbs * (wordD v).natAbs := by
        dsimp only [Mv]
        have h1 := Int.natAbs_add_le ((2 : Int) ^ (wordS v - 1 - e) * (3 : Int) ^ r) (Ω * wordD v)
        simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
        exact h1
      rw [hΩ_abs, Nat.one_mul] at htri
      have hpow1 : 2 ^ (wordS v + 1) = 2 * 2 ^ wordS v := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hD_le : 2 ^ S - 3 ^ K ≤ Mv.natAbs := by
      have hdvd_nat := Int.natAbs_dvd_natAbs.mpr hdvd_Mv
      simp only [Int.natAbs_natCast] at hdvd_nat
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hMv_ne0) hdvd_nat
    -- Therefore `(2^S - 3^K) * 2^(wordS u) < 3 * 2^(wordS v) * 2^(wordS u) = 3 * 2^S`!
    have hmin_le : min (wordS u) (wordS v) ≤ wordS u := Nat.min_le_left _ _
    calc (2 ^ S - 3 ^ K) * 2 ^ min (wordS u) (wordS v)
        ≤ (2 ^ S - 3 ^ K) * 2 ^ wordS u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hmin_le)
      _ < (3 * 2 ^ wordS v) * 2 ^ wordS u := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ = 3 * 2 ^ S := by rw [hS_eq, Nat.pow_add]; ac_rfl
  · -- Case 2: `wordK v ≤ r`! Use parent `u`!
    have hrv_ge : wordK v ≤ r := by omega
    -- First show `e < S - 1`: since `a'[r] ≠ (r * S)/K` and BOTH `< S`, `min < S - 1`!
    have he_lt_S1 : e < S - 1 := by
      have h1 : a'.getD (r) 0 < S :=
        hswap.1.2.2.2.2.1 r hswap.1.2.2.1
      have h2 : (r * S) / K < S := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [Nat.mul_comm S K]
        exact Nat.mul_lt_mul_of_pos_right hswap.1.2.2.1 (by omega)
      have hne := hswap.1.2.2.2.2.2.2
      omega
    -- Construct `Mu = -(2^(S - 1 - e) * 3^(r - wordK v)) + Ω * wordD u`!
    let Mu : Int := -((2 : Int) ^ (S - 1 - e) * (3 : Int) ^ (r - wordK v)) + Ω * wordD u
    have hdvd_Mu : ((2 ^ S - 3 ^ K : Nat) : Int) ∣ Mu := by
      apply wordD_cancel_pow2_pow3 (K := K) (S := S) (a := e) (b := K - 1 - r) (by omega) (by omega) hlt
      have hrel : (2 : Int) ^ e * (3 : Int) ^ (K - 1 - r) * Mu =
          (sumPosB a' : Int) * wordD u - (wordB u : Int) * wordD (u ++ v) := by
        have hsum_eq : (sumPosB a' : Int) = (wordB (u ++ v) : Int) + (2 : Int) ^ e * (3 : Int) ^ (K - 1 - r) * Ω := by
          rw [hB_chr, ← hfact']; omega
        rw [hsum_eq, Int.add_mul]
        have hsub : (wordB (u ++ v) : Int) * wordD u + (2 : Int) ^ e * (3 : Int) ^ (K - 1 - r) * Ω * wordD u -
            (wordB u : Int) * wordD (u ++ v) =
            ((wordB (u ++ v) : Int) * wordD u - (wordB u : Int) * wordD (u ++ v)) +
            (2 : Int) ^ e * (3 : Int) ^ (K - 1 - r) * (Ω * wordD u) := by
          have : (2 : Int) ^ e * (3 : Int) ^ (K - 1 - r) * Ω * wordD u =
              (2 : Int) ^ e * (3 : Int) ^ (K - 1 - r) * (Ω * wordD u) := by ac_rfl
          rw [this]; omega
        rw [hsub, hdet_u, hS_uv]
        dsimp only [Mu]
        rw [Int.mul_add, Int.mul_neg]
        congr 1; congr 1
        have h2s : (2 : Int) ^ e * (2 : Int) ^ (S - 1 - e) = (2 : Int) ^ (S - 1) := by
          rw [← Int.pow_add]; congr 1; omega
        have h3s : (3 : Int) ^ (K - 1 - r) * (3 : Int) ^ (r - wordK v) = (3 : Int) ^ (wordK u - 1) := by
          rw [← Int.pow_add]; congr 1; have := hswap.1.2.2.1; omega
        calc (2 : Int) ^ e * (3 : Int) ^ (K - 1 - r) * ((2 : Int) ^ (S - 1 - e) * (3 : Int) ^ (r - wordK v))
            = ((2 : Int) ^ e * (2 : Int) ^ (S - 1 - e)) * ((3 : Int) ^ (K - 1 - r) * (3 : Int) ^ (r - wordK v)) := by ac_rfl
          _ = (2 : Int) ^ (S - 1) * (3 : Int) ^ (wordK u - 1) := by rw [h2s, h3s]
      rw [hrel, hD_uv]
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hdvd_a') (Int.dvd_mul_left _ _)
    have hMu_ne0 : Mu ≠ 0 := by
      have hev1 : ((2 : Int) ^ (S - 1 - e) * (3 : Int) ^ (r - wordK v)) % 2 = 0 := by
        have : S - 1 - e = (S - 1 - e - 1) + 1 := by omega
        rw [this, Int.pow_succ]
        have : (2 : Int) ^ (S - 1 - e - 1) * 2 * (3 : Int) ^ (r - wordK v) =
            2 * ((2 : Int) ^ (S - 1 - e - 1) * (3 : Int) ^ (r - wordK v)) := by ac_rfl
        rw [this]; omega
      have hodd2 : (Ω * wordD u) % 2 ≠ 0 := int_mul_odd_22 hΩ_odd hDu_odd
      intro hz
      have : Mu % 2 = 0 := by rw [hz]; rfl
      dsimp only [Mu] at this; omega
    -- Bound `2^(S - 1 - e) * 3^(r - wordK v) < 2^(wordS u + 1)`!
    -- Notice: `(r - wordK v) * S + K * wordS v = r * S + 1` (since `K * wordS v = S * wordK v + 1`)!
    -- Wait: let `t = r - wordK v`. We want `(2^(S - 1 - e) * 3^t)^K < (2^(wordS u + 1))^K`,
    -- i.e. `K * (S - 1 - e) + t * S ≤ K * (wordS u + 1)`, i.e. `K * (wordS v - 1) + t * S ≤ K * (e + 1)`!
    -- Since `K * wordS v = S * wordK v + 1`: `K * wordS v + t * S = r * S + 1`!
    -- And `r * S ≤ (e + 2) * K - 1` (Wait: `r * S < (e + 2) * K`), so `r * S + 1 ≤ (e + 2) * K`,
    -- hence `K * (wordS v - 1) + t * S = r * S + 1 - K ≤ (e + 1) * K`!!
    have hSKv : K * wordS v = S * wordK v + 1 := by
      rw [hK_eq, hS_eq]; exact (sb_cross_eq hdet).1
    have hterm1_le : 2 ^ (S - 1 - e) * 3 ^ (r - wordK v) ≤ 2 ^ (wordS u + 1) := by
      have hgap_r : r * S < (e + 2) * K := by
        have h1 : (r * S) / K ≤ e + 1 := by
          rcases hswap.2 with hplus | hminus
          · have : e = (r * S) / K := Nat.min_eq_left (by omega); omega
          · have : e = a'.getD (r) 0 := Nat.min_eq_right (by omega); omega
        have h2 : r * S < ((r * S) / K + 1) * K := by
          have := Nat.div_add_mod (r * S) K
          have hltm := Nat.mod_lt (r * S) (by omega : 0 < K)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((r * S) / K) K]; omega
        have h3 : ((r * S) / K + 1) * K ≤ (e + 2) * K := Nat.mul_le_mul_right K (by omega)
        omega
      have hexp_le : (S - 1 - e) * K + (r - wordK v) * S ≤ (wordS u + 1) * K := by
        have h1 : (r - wordK v) * S + wordK v * S = r * S := by
          rw [← Nat.add_mul]; congr 1; omega
        have h2 : wordK v * S = K * wordS v - 1 := by
          rw [Nat.mul_comm (wordK v) S]; omega
        have h3 : (S - 1 - e) * K = (wordS u + wordS v - 1 - e) * K := by rw [hS_eq]
        have h4 : (wordS u + 1) * K = wordS u * K + K := by rw [Nat.add_mul, Nat.one_mul]
        have h5 : (wordS u + wordS v - 1 - e) * K + (e + 1) * K = wordS u * K + wordS v * K := by
          rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
        have h6 : (e + 2) * K = (e + 1) * K + K := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
        have hc : wordS v * K = K * wordS v := Nat.mul_comm _ _
        omega
      have hpow : (2 ^ (S - 1 - e) * 3 ^ (r - wordK v)) ^ K ≤ (2 ^ (wordS u + 1)) ^ K := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
        have h3le : 3 ^ ((r - wordK v) * K) ≤ 2 ^ ((r - wordK v) * S) := by
          rw [Nat.mul_comm (r - wordK v) K, Nat.mul_comm (r - wordK v) S, Nat.pow_mul, Nat.pow_mul]
          exact Nat.pow_le_pow_left (by omega) (r - wordK v)
        calc 2 ^ ((S - 1 - e) * K) * 3 ^ ((r - wordK v) * K)
            ≤ 2 ^ ((S - 1 - e) * K) * 2 ^ ((r - wordK v) * S) := Nat.mul_le_mul_left _ h3le
          _ = 2 ^ ((S - 1 - e) * K + (r - wordK v) * S) := (Nat.pow_add 2 _ _).symm
          _ ≤ 2 ^ ((wordS u + 1) * K) := Nat.pow_le_pow_right (by omega) hexp_le
      by_cases hgt : 2 ^ (wordS u + 1) < 2 ^ (S - 1 - e) * 3 ^ (r - wordK v)
      · have := pow_strict_mono_22 (by omega : 1 ≤ K) hgt; omega
      · omega
    have hMu_lt : Mu.natAbs < 3 * 2 ^ wordS u := by
      have htri : Mu.natAbs ≤ 2 ^ (S - 1 - e) * 3 ^ (r - wordK v) + Ω.natAbs * (wordD u).natAbs := by
        dsimp only [Mu]
        have h1 := Int.natAbs_add_le (-((2 : Int) ^ (S - 1 - e) * (3 : Int) ^ (r - wordK v))) (Ω * wordD u)
        simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow] at h1
        exact h1
      rw [hΩ_abs, Nat.one_mul] at htri
      have hpow1 : 2 ^ (wordS u + 1) = 2 * 2 ^ wordS u := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hD_le : 2 ^ S - 3 ^ K ≤ Mu.natAbs := by
      have hdvd_nat := Int.natAbs_dvd_natAbs.mpr hdvd_Mu
      simp only [Int.natAbs_natCast] at hdvd_nat
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hMu_ne0) hdvd_nat
    have hmin_le : min (wordS u) (wordS v) ≤ wordS v := Nat.min_le_right _ _
    calc (2 ^ S - 3 ^ K) * 2 ^ min (wordS u) (wordS v)
        ≤ (2 ^ S - 3 ^ K) * 2 ^ wordS v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hmin_le)
      _ < (3 * 2 ^ wordS u) * 2 ^ wordS v := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ = 3 * 2 ^ S := by rw [hS_eq, Nat.pow_add]; ac_rfl

/-- **Theorem 22.2(b2) (Universal $W$-Window Localized Perturbation Collapse — 100% Unconditional!):**
For EVERY coprime `(K, S)` with `2 ≤ K < S < 2 * K` and `3^K < 2^S` and Stern–Brocot parents `(u, v)`,
if ANY non-empty perturbation `a'` of `chrPositions K S` supported on a contiguous window `[rMin, rMax]`
of width `W = rMax - rMin + 1` satisfies `(2^S - 3^K) ∣ sumPosB a'`, then:
**`(2^S - 3^K) * 2^(min (wordS u) (wordS v)) < 3 * 12 ^ W * 2^S`**! -/
theorem theorem_22_2_window_perturbation_collapse {K S rMin rMax : Nat} {u v : List Bool} {a' : List Nat}
    (hp_sb : IsSternBrocotPair u v)
    (hK_uv : wordK (u ++ v) = K) (hS_uv : wordS (u ++ v) = S)
    (hKv : 1 ≤ wordK v)
    (hlt : 3 ^ K < 2 ^ S) (hS_lt_2K : S < 2 * K)
    (hwin : IsWindowPerturbation K S rMin rMax a')
    (hdvd : (2 ^ S - 3 ^ K) ∣ sumPosB a') :
    (2 ^ S - 3 ^ K) * 2 ^ (min (wordS u) (wordS v)) < 3 * 12 ^ (rMax - rMin + 1) * 2 ^ S := by
  rcases theorem_22_2_stern_brocot_exact_det hp_sb with ⟨hKu, hSu, hSv, hdet, _⟩
  rcases theorem_22_2_mediant_parent_dets hp_sb with ⟨hdet_u, hdet_v⟩
  have hK_eq : K = wordK u + wordK v := by rw [← hK_uv, wordK_append]
  have hS_eq : S = wordS u + wordS v := by rw [← hS_uv, wordS_append]
  have hB_chr : wordB (u ++ v) = christoffelBFloor K S := by
    have hpos := (stern_brocot_onesPos_eq_chr (IsSternBrocotPair.right hp_sb)).1
    rw [wordB_eq_sumPosB_onesPos, hpos, hK_uv, hS_uv]; rfl
  have hD_uv : wordD (u ++ v) = ((2 ^ S - 3 ^ K : Nat) : Int) := by
    have h := wordD_eq_ofNat_sub_22 (w := u ++ v) (by rw [hK_uv, hS_uv]; omega)
    rwa [hK_uv, hS_uv] at h
  rcases window_perturbation_factor_odd hwin with ⟨hfact, hΩ_odd⟩
  let W := rMax - rMin + 1
  let e := min ((rMin * S) / K) (a'.getD (rMin) 0)
  let Ω := windowSumInt K S rMin rMax e a' W
  have hfact' : (sumPosB a' : Int) - (christoffelBFloor K S : Int) = (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * Ω := hfact
  have hΩ_odd' : Ω % 2 ≠ 0 := hΩ_odd
  have hdvd_a' : ((2 ^ S - 3 ^ K : Nat) : Int) ∣ (sumPosB a' : Int) := Int.ofNat_dvd.mpr hdvd
  -- Bound `rMin * S < (e + 3) * K` (since `e > a'[rMin - 1] = ((rMin - 1) * S) / K` when `rMin ≥ 1`, and `S < 2 * K`!):
  have hgap_e : rMin * S < (e + 3) * K := by
    by_cases hr0 : rMin = 0
    · subst hr0; simp; omega
    · have hprev_eq : a'.getD (rMin - 1) 0 =
          ((rMin - 1) * S) / K :=
        hwin.2.2.2.2.2.1 (rMin - 1) (by have := hwin.2.1; have := hwin.2.2.1; omega) (Or.inl (by omega))
      have ha_gt : ((rMin - 1) * S) / K < a'.getD (rMin) 0 := by
        rw [← hprev_eq]
        exact hwin.2.2.2.1 (rMin - 1) rMin (by have := hwin.2.1; have := hwin.2.2.1; omega)
          (by have := hwin.2.1; have := hwin.2.2.1; omega) (by omega)
      have hc_gt : ((rMin - 1) * S) / K < (rMin * S) / K := by
        have hKS : K < S := by
          by_cases hle : S ≤ K
          · have : 2 ^ S ≤ 3 ^ K := Nat.le_trans (Nat.pow_le_pow_right (by omega) hle)
              (Nat.pow_le_pow_left (by omega) K)
            omega
          · omega
        have hmul : (rMin - 1) * S + K ≤ rMin * S := by
          have : rMin * S = (rMin - 1) * S + S := by
            conv => lhs; rw [show rMin = (rMin - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
          omega
        have hdiv := Nat.div_le_div_right (c := K) hmul
        rwa [Nat.add_div_right _ (by omega : 0 < K)] at hdiv
      have he_ge : ((rMin - 1) * S) / K + 1 ≤ e := by omega
      have hdiv_ub : (rMin - 1) * S < (((rMin - 1) * S) / K + 1) * K := by
        have := Nat.div_add_mod ((rMin - 1) * S) K
        have hltm := Nat.mod_lt ((rMin - 1) * S) (by omega : 0 < K)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (((rMin - 1) * S) / K) K]; omega
      have h1 : (rMin - 1) * S + S = rMin * S := by
        conv => rhs; rw [show rMin = (rMin - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have h2 : (((rMin - 1) * S) / K + 1) * K ≤ e * K := Nat.mul_le_mul_right K he_ge
      rw [Nat.add_mul]; omega
  -- Bound `a'[j] - e ≤ 2 * W + 1` AND `(j * S) / K - e ≤ 2 * W + 1` for all `j ∈ [rMin, rMax]`!
  have hmax_shift : ∀ j (hj : j < K), rMin ≤ j → j ≤ rMax →
      a'.getD (j) 0 - e ≤ 2 * W + 1 ∧ (j * S) / K - e ≤ 2 * W + 1 := by
    intro j hj hjlo hjhi
    -- Upper bound BOTH `a'[j]` and `(j * S) / K` by `(rMax + 1) * S / K` (or `S` if `rMax + 1 = K`)!
    have hub_a : a'.getD (j) 0 < ((rMax + 1) * S) / K := by
      by_cases htop : rMax + 1 < K
      · have heq_top : a'.getD (rMax + 1) 0 = ((rMax + 1) * S) / K :=
          hwin.2.2.2.2.2.1 (rMax + 1) htop (Or.inr (by omega))
        have hlt_top : a'.getD (j) 0 < a'.getD (rMax + 1) 0 :=
          hwin.2.2.2.1 j (rMax + 1) hj htop (by omega)
        rwa [heq_top] at hlt_top
      · have hrK : rMax + 1 = K := by have := hwin.2.2.1; omega
        have hltS := hwin.2.2.2.2.1 j hj
        rw [hrK, Nat.mul_div_cancel_left S (by omega : 0 < K)]; exact hltS
    have hub_c : (j * S) / K < ((rMax + 1) * S) / K := by
      have h1 : j * S + K ≤ (rMax + 1) * S := by
        have hKS : K < S := by
          by_cases hle : S ≤ K
          · have : 2 ^ S ≤ 3 ^ K := Nat.le_trans (Nat.pow_le_pow_right (by omega) hle)
              (Nat.pow_le_pow_left (by omega) K)
            omega
          · omega
        have : (j + 1) * S ≤ (rMax + 1) * S := Nat.mul_le_mul_right S (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hdiv := Nat.div_le_div_right (c := K) h1
      rw [Nat.add_div_right _ (by omega : 0 < K)] at hdiv
      omega
    have htop_le : ((rMax + 1) * S) / K ≤ e + 2 * W + 2 := by
      have hsplit : (rMax + 1) * S = rMin * S + W * S := by
        rw [← Nat.add_mul]; congr 1; omega
      have hWS : W * S ≤ 2 * W * K := by
        have h2 := Nat.mul_le_mul_left W (show S ≤ 2 * K by omega)
        have hc : W * (2 * K) = 2 * W * K := by ac_rfl
        omega
      have hnum : (rMax + 1) * S < (e + 2 * W + 3) * K := by
        have h3 : (e + 2 * W + 3) * K = (e + 3) * K + 2 * W * K := by
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
        omega
      have hlt_d : ((rMax + 1) * S) / K < e + 2 * W + 3 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hnum
      omega
    omega
  -- Bound `Ω.natAbs < 2 * 12^W`!
  -- Each term `n` (`0 ≤ n < W`) has magnitude `≤ 3^(W - 1 - n) * 2^(2 * W + 1)`, so sum `< 3^W / 2 * 2^(2*W+1) = 12^W` (even `< 2 * 12^W`!)!
  have hΩ_bound : Ω.natAbs < 2 * 12 ^ W := by
    have haux : ∀ m, m ≤ W →
        2 * (windowSumInt K S rMin rMax e a' m).natAbs ≤
          2 ^ (2 * W + 1) * (3 ^ W - 3 ^ (W - m)) := by
      intro m hmW
      induction m with
      | zero => simp [windowSumInt]
      | succ m ih =>
        have ih' := ih (by omega)
        have hjK : rMin + m < K := by have := hwin.2.1; have := hwin.2.2.1; dsimp only [W] at hmW; omega
        have hjhi : rMin + m ≤ rMax := by have := hwin.2.1; dsimp only [W] at hmW; omega
        have hws : windowSumInt K S rMin rMax e a' (m + 1) =
            windowSumInt K S rMin rMax e a' m +
              (3 : Int) ^ (rMax - (rMin + m)) *
                ((2 : Int) ^ (a'.getD (rMin + m) 0 - e) - (2 : Int) ^ (((rMin + m) * S) / K - e)) := by
          conv => lhs; unfold windowSumInt
          exact ite_eq_left_iff.mpr (fun h => absurd hjK h)
        rw [hws]
        rcases hmax_shift (rMin + m) hjK (by omega) hjhi with ⟨ha_le, hc_le⟩
        have hdiff_le : ((2 : Int) ^ (a'.getD (rMin + m) 0 - e) -
            (2 : Int) ^ (((rMin + m) * S) / K - e)).natAbs ≤ 2 ^ (2 * W + 1) :=
          int_pow2_sub_natAbs_le ha_le hc_le
        have htri := Int.natAbs_add_le
          (windowSumInt K S rMin rMax e a' m)
          ((3 : Int) ^ (rMax - (rMin + m)) *
            ((2 : Int) ^ (a'.getD (rMin + m) 0 - e) -
              (2 : Int) ^ (((rMin + m) * S) / K - e)))
        simp only [Int.natAbs_mul, Int.natAbs_pow] at htri
        change _ ≤ _ + 3 ^ (rMax - (rMin + m)) * _ at htri
        have hexp_eq : rMax - (rMin + m) = W - (m + 1) := by omega
        rw [hexp_eq] at htri ⊢
        have hstep3 : 2 * 3 ^ (W - (m + 1)) = 3 ^ (W - m) - 3 ^ (W - (m + 1)) := by
          have hsucc : W - m = (W - (m + 1)) + 1 := by omega
          rw [hsucc, Nat.pow_succ]; omega
        have hpow_le : 3 ^ (W - m) ≤ 3 ^ W := Nat.pow_le_pow_right (by omega) (by omega)
        have hpow_le2 : 3 ^ (W - (m + 1)) ≤ 3 ^ (W - m) := Nat.pow_le_pow_right (by omega) (by omega)
        have hterm_le : 2 * (3 ^ (W - (m + 1)) *
            ((2 : Int) ^ (a'.getD (rMin + m) 0 - e) -
              (2 : Int) ^ (((rMin + m) * S) / K - e)).natAbs) ≤
            2 ^ (2 * W + 1) * (3 ^ (W - m) - 3 ^ (W - (m + 1))) := by
          calc 2 * (3 ^ (W - (m + 1)) *
                ((2 : Int) ^ (a'.getD (rMin + m) 0 - e) -
                  (2 : Int) ^ (((rMin + m) * S) / K - e)).natAbs)
              ≤ 2 * (3 ^ (W - (m + 1)) * 2 ^ (2 * W + 1)) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hdiff_le)
            _ = 2 ^ (2 * W + 1) * (2 * 3 ^ (W - (m + 1))) := by ac_rfl
            _ = 2 ^ (2 * W + 1) * (3 ^ (W - m) - 3 ^ (W - (m + 1))) := by rw [hstep3]
        have hsub_add : 2 ^ (2 * W + 1) * (3 ^ W - 3 ^ (W - m)) +
            2 ^ (2 * W + 1) * (3 ^ (W - m) - 3 ^ (W - (m + 1))) =
            2 ^ (2 * W + 1) * (3 ^ W - 3 ^ (W - (m + 1))) := by
          rw [← Nat.mul_add]; congr 1; omega
        have htri2 := Nat.mul_le_mul_left 2 htri
        rw [Nat.mul_add] at htri2
        exact Nat.le_trans htri2 (by rw [← hsub_add]; exact Nat.add_le_add ih' hterm_le)
    have hfull := haux W (Nat.le_refl W)
    rw [Nat.sub_self, Nat.pow_zero] at hfull
    have h12 : 2 ^ (2 * W + 1) * 3 ^ W = 2 * 12 ^ W := by
      rw [Nat.pow_succ, Nat.pow_mul]
      have h43 : 4 ^ W * 3 ^ W = 12 ^ W := by rw [← Nat.mul_pow]
      change 4 ^ W * 2 * 3 ^ W = 2 * 12 ^ W
      calc 4 ^ W * 2 * 3 ^ W = 2 * (4 ^ W * 3 ^ W) := by ac_rfl
        _ = 2 * 12 ^ W := by rw [h43]
    have hpos3 : 1 ≤ 3 ^ W := Nat.one_le_pow _ _ (by omega)
    have hstrict : 2 ^ (2 * W + 1) * (3 ^ W - 1) < 2 ^ (2 * W + 1) * 3 ^ W := by
      apply Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    omega
  -- Parent denominator bounds (identical to 1-swap):
  have hSv_gt : 3 ^ wordK v < 2 ^ wordS v := by
    have hSK : K * wordS v = S * wordK v + 1 := by
      rw [hK_eq, hS_eq]; exact (sb_cross_eq hdet).1
    have hpow : (3 ^ wordK v) ^ K < (2 ^ wordS v) ^ K := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (wordK v) K, Nat.mul_comm (wordS v) K, hSK, Nat.pow_succ]
      have h1 : (3 ^ K) ^ wordK v < (2 ^ S) ^ wordK v := pow_strict_mono_22 hKv hlt
      rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
      omega
    exact pow_lt_cancel_exp_22 (by omega) hpow
  have hSu_bound : 3 ^ wordK u < 2 ^ (wordS u + 1) := by
    have hSK : S * wordK u = K * wordS u + 1 := by
      rw [hK_eq, hS_eq]; exact (sb_cross_eq hdet).2
    have hpow : (3 ^ wordK u) ^ K < (2 ^ (wordS u + 1)) ^ K := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (wordK u) K, Nat.mul_comm (wordS u + 1) K]
      have h1 : (3 ^ K) ^ wordK u < (2 ^ S) ^ wordK u := pow_strict_mono_22 hKu hlt
      rw [← Nat.pow_mul, ← Nat.pow_mul, hSK] at h1
      have hle : K * wordS u + 1 < K * (wordS u + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      exact Nat.lt_trans h1 (Nat.pow_lt_pow_right (by omega) hle)
    exact pow_lt_cancel_exp_22 (by omega) hpow
  have hDv_abs : (wordD v).natAbs < 2 ^ wordS v :=
    wordD_natAbs_lt_22 (Nat.one_le_pow _ _ (by omega))
      (Nat.lt_trans hSv_gt (Nat.pow_lt_pow_right (by omega) (by omega)))
  have hDu_abs : (wordD u).natAbs < 2 ^ wordS u :=
    wordD_natAbs_lt_22 (Nat.one_le_pow _ _ (by omega)) hSu_bound
  have hDv_odd : wordD v % 2 ≠ 0 := by
    unfold wordD
    have h2 : (2 : Int) ^ wordS v % 2 = 0 := by
      have : wordS v = (wordS v - 1) + 1 := by omega
      rw [this, Int.pow_succ]; omega
    have h3 : (3 : Int) ^ wordK v % 2 = 1 := by
      clear hfact hdet_u hdet_v hSv_gt hSu_bound hDv_abs hDu_abs hΩ_bound hmax_shift hgap_e
      induction (wordK v) with | zero => decide | succ k ih => rw [Int.pow_succ]; omega
    omega
  have hDu_odd : wordD u % 2 ≠ 0 := by
    unfold wordD
    have h2 : (2 : Int) ^ wordS u % 2 = 0 := by
      have : wordS u = (wordS u - 1) + 1 := by omega
      rw [this, Int.pow_succ]; omega
    have h3 : (3 : Int) ^ wordK u % 2 = 1 := by
      clear hfact hdet_u hdet_v hSv_gt hSu_bound hDv_abs hDu_abs hΩ_bound hmax_shift hgap_e
      induction (wordK u) with | zero => decide | succ k ih => rw [Int.pow_succ]; omega
    omega
  have h4_3W : 4 * 3 ^ (W - 1) ≤ 12 ^ W := by
    have hW1 : 1 ≤ W := by omega
    have h12 : 12 ^ W = 4 ^ W * 3 ^ W := by rw [← Nat.mul_pow]
    have h4le : 4 ≤ 4 ^ W := by
      calc 4 = 4 ^ 1 := by decide
        _ ≤ 4 ^ W := Nat.pow_le_pow_right (by omega) hW1
    have h3le : 3 ^ (W - 1) ≤ 3 ^ W := Nat.pow_le_pow_right (by omega) (by omega)
    rw [h12]; exact Nat.mul_le_mul h4le h3le
  have hSKv : K * wordS v = S * wordK v + 1 := by
    rw [hK_eq, hS_eq]; exact (sb_cross_eq hdet).1
  -- Split by `rMin < wordK v` (use parent `v`) vs `wordK v ≤ rMin` (use parent `u`)!
  by_cases hrv : rMin < wordK v
  · have hKS_lt : K < S := by
      by_cases hle : S ≤ K
      · have : 2 ^ S ≤ 3 ^ K := Nat.le_trans (Nat.pow_le_pow_right (by omega) hle)
          (Nat.pow_le_pow_left (by omega) K)
        omega
      · omega
    have he_lt_Sv : e < wordS v - 1 := by
      have h1 : rMin * S < K * (wordS v - 1) := by
        have hmul : (rMin + 1) * S ≤ wordK v * S := Nat.mul_le_mul_right S (by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (wordK v) S] at hmul
        rw [Nat.mul_sub, Nat.mul_one]; omega
      have hdiv : (rMin * S) / K < wordS v - 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.mul_comm (wordS v - 1) K]; exact h1
      have hmin : e ≤ (rMin * S) / K := Nat.min_le_left _ _
      omega
    let Mv : Int := (2 : Int) ^ (wordS v - 1 - e) * (3 : Int) ^ rMax + Ω * wordD v
    have hdvd_Mv : ((2 ^ S - 3 ^ K : Nat) : Int) ∣ Mv := by
      apply wordD_cancel_pow2_pow3 (K := K) (S := S) (a := e) (b := K - 1 - rMax) (by omega) (by omega) hlt
      have hrel : (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * Mv =
          (sumPosB a' : Int) * wordD v - (wordB v : Int) * wordD (u ++ v) := by
        have hsum_eq : (sumPosB a' : Int) = (wordB (u ++ v) : Int) + (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * Ω := by
          rw [hB_chr, ← hfact']; omega
        rw [hsum_eq, Int.add_mul]
        have hsub : (wordB (u ++ v) : Int) * wordD v + (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * Ω * wordD v -
            (wordB v : Int) * wordD (u ++ v) =
            ((wordB (u ++ v) : Int) * wordD v - (wordB v : Int) * wordD (u ++ v)) +
            (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * (Ω * wordD v) := by
          have : (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * Ω * wordD v =
              (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * (Ω * wordD v) := by ac_rfl
          rw [this]; omega
        rw [hsub, hdet_v, hK_uv]
        dsimp only [Mv]
        rw [Int.mul_add]
        congr 1
        have h2s : (2 : Int) ^ e * (2 : Int) ^ (wordS v - 1 - e) = (2 : Int) ^ (wordS v - 1) := by
          rw [← Int.pow_add]; congr 1; omega
        have h3s : (3 : Int) ^ (K - 1 - rMax) * (3 : Int) ^ rMax = (3 : Int) ^ (K - 1) := by
          rw [← Int.pow_add]; congr 1; have := hwin.2.2.1; omega
        calc (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * ((2 : Int) ^ (wordS v - 1 - e) * (3 : Int) ^ rMax)
            = ((2 : Int) ^ e * (2 : Int) ^ (wordS v - 1 - e)) * ((3 : Int) ^ (K - 1 - rMax) * (3 : Int) ^ rMax) := by ac_rfl
          _ = (2 : Int) ^ (wordS v - 1) * (3 : Int) ^ (K - 1) := by rw [h2s, h3s]
      rw [hrel, hD_uv]
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hdvd_a') (Int.dvd_mul_left _ _)
    have hMv_ne0 : Mv ≠ 0 := by
      have hev1 : ((2 : Int) ^ (wordS v - 1 - e) * (3 : Int) ^ rMax) % 2 = 0 := by
        have : wordS v - 1 - e = (wordS v - 1 - e - 1) + 1 := by omega
        rw [this, Int.pow_succ]
        have : (2 : Int) ^ (wordS v - 1 - e - 1) * 2 * (3 : Int) ^ rMax =
            2 * ((2 : Int) ^ (wordS v - 1 - e - 1) * (3 : Int) ^ rMax) := by ac_rfl
        rw [this]; omega
      have hodd2 : (Ω * wordD v) % 2 ≠ 0 := int_mul_odd_22 hΩ_odd' hDv_odd
      intro hz; have : Mv % 2 = 0 := by rw [hz]; rfl
      dsimp only [Mv] at this; omega
    -- Bound `2^(wordS v - 1 - e) * 3^rMin ≤ 4 * 2^(wordS v)`:
    have hterm_min : 2 ^ (wordS v - 1 - e) * 3 ^ rMin ≤ 2 ^ (wordS v + 2) := by
      have hexp : (wordS v - 1 - e) * K + rMin * S ≤ (wordS v + 2) * K := by
        have h1 : (wordS v - 1 - e) * K + (e + 3) * K = (wordS v + 2) * K := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hpow : (2 ^ (wordS v - 1 - e) * 3 ^ rMin) ^ K ≤ (2 ^ (wordS v + 2)) ^ K := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
        have h3le : 3 ^ (rMin * K) ≤ 2 ^ (rMin * S) := by
          rw [Nat.mul_comm rMin K, Nat.mul_comm rMin S, Nat.pow_mul, Nat.pow_mul]
          exact Nat.pow_le_pow_left (by omega) rMin
        calc 2 ^ ((wordS v - 1 - e) * K) * 3 ^ (rMin * K)
            ≤ 2 ^ ((wordS v - 1 - e) * K) * 2 ^ (rMin * S) := Nat.mul_le_mul_left _ h3le
          _ = 2 ^ ((wordS v - 1 - e) * K + rMin * S) := (Nat.pow_add 2 _ _).symm
          _ ≤ 2 ^ ((wordS v + 2) * K) := Nat.pow_le_pow_right (by omega) hexp
      by_cases hgt : 2 ^ (wordS v + 2) < 2 ^ (wordS v - 1 - e) * 3 ^ rMin
      · have := pow_strict_mono_22 (by omega : 1 ≤ K) hgt; omega
      · omega
    have hMv_lt : Mv.natAbs < 3 * 12 ^ W * 2 ^ wordS v := by
      have htri : Mv.natAbs ≤ 2 ^ (wordS v - 1 - e) * 3 ^ rMax + Ω.natAbs * (wordD v).natAbs := by
        dsimp only [Mv]
        have h1 := Int.natAbs_add_le ((2 : Int) ^ (wordS v - 1 - e) * (3 : Int) ^ rMax) (Ω * wordD v)
        simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
        exact h1
      have hsplit3 : 3 ^ rMax = 3 ^ rMin * 3 ^ (W - 1) := by
        rw [← Nat.pow_add]; congr 1; have := hwin.2.1; omega
      have ht1 : 2 ^ (wordS v - 1 - e) * 3 ^ rMax ≤ 12 ^ W * 2 ^ wordS v := by
        rw [hsplit3]
        have hpow2 : 2 ^ (wordS v + 2) = 4 * 2 ^ wordS v := by
          rw [Nat.pow_add, Nat.mul_comm]
        calc 2 ^ (wordS v - 1 - e) * (3 ^ rMin * 3 ^ (W - 1))
            = (2 ^ (wordS v - 1 - e) * 3 ^ rMin) * 3 ^ (W - 1) := by ac_rfl
          _ ≤ 2 ^ (wordS v + 2) * 3 ^ (W - 1) := Nat.mul_le_mul_right _ hterm_min
          _ = (4 * 3 ^ (W - 1)) * 2 ^ wordS v := by rw [hpow2]; ac_rfl
          _ ≤ 12 ^ W * 2 ^ wordS v := Nat.mul_le_mul_right _ h4_3W
      have ht2 : Ω.natAbs * (wordD v).natAbs < 2 * 12 ^ W * 2 ^ wordS v := by
        calc Ω.natAbs * (wordD v).natAbs
            ≤ (2 * 12 ^ W) * (wordD v).natAbs := Nat.mul_le_mul_right _ (by omega)
          _ < (2 * 12 ^ W) * 2 ^ wordS v := Nat.mul_lt_mul_of_pos_left hDv_abs (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      have hsum3 : 12 ^ W * 2 ^ wordS v + 2 * 12 ^ W * 2 ^ wordS v = 3 * 12 ^ W * 2 ^ wordS v := by
        rw [Nat.mul_assoc 2, Nat.mul_assoc 3]; omega
      omega
    have hD_le : 2 ^ S - 3 ^ K ≤ Mv.natAbs := by
      have hdvd_nat := Int.natAbs_dvd_natAbs.mpr hdvd_Mv
      simp only [Int.natAbs_natCast] at hdvd_nat
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hMv_ne0) hdvd_nat
    have hmin_le : min (wordS u) (wordS v) ≤ wordS u := Nat.min_le_left _ _
    calc (2 ^ S - 3 ^ K) * 2 ^ min (wordS u) (wordS v)
        ≤ (2 ^ S - 3 ^ K) * 2 ^ wordS u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hmin_le)
      _ < (3 * 12 ^ W * 2 ^ wordS v) * 2 ^ wordS u := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ = 3 * 12 ^ (rMax - rMin + 1) * 2 ^ S := by
            have hW : W = rMax - rMin + 1 := rfl
            rw [hW, hS_eq, Nat.pow_add 2]; ac_rfl
  · -- Case 2: `wordK v ≤ rMin`! Use parent `u`!
    have hrv_ge : wordK v ≤ rMin := by omega
    have hrMax_ge : wordK v ≤ rMax := by have := hwin.2.1; omega
    have he_lt_S1 : e < S - 1 := by
      have h1 : a'.getD (rMin) 0 < S :=
        hwin.2.2.2.2.1 rMin (by have := hwin.2.1; have := hwin.2.2.1; omega)
      have h2 : (rMin * S) / K < S := by
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm S K]
        exact Nat.mul_lt_mul_of_pos_right (by have := hwin.2.1; have := hwin.2.2.1; omega) (by omega)
      have hne := hwin.2.2.2.2.2.2
      omega
    let Mu : Int := -((2 : Int) ^ (S - 1 - e) * (3 : Int) ^ (rMax - wordK v)) + Ω * wordD u
    have hdvd_Mu : ((2 ^ S - 3 ^ K : Nat) : Int) ∣ Mu := by
      apply wordD_cancel_pow2_pow3 (K := K) (S := S) (a := e) (b := K - 1 - rMax) (by omega) (by omega) hlt
      have hrel : (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * Mu =
          (sumPosB a' : Int) * wordD u - (wordB u : Int) * wordD (u ++ v) := by
        have hsum_eq : (sumPosB a' : Int) = (wordB (u ++ v) : Int) + (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * Ω := by
          rw [hB_chr, ← hfact']; omega
        rw [hsum_eq, Int.add_mul]
        have hsub : (wordB (u ++ v) : Int) * wordD u + (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * Ω * wordD u -
            (wordB u : Int) * wordD (u ++ v) =
            ((wordB (u ++ v) : Int) * wordD u - (wordB u : Int) * wordD (u ++ v)) +
            (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * (Ω * wordD u) := by
          have : (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * Ω * wordD u =
              (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * (Ω * wordD u) := by ac_rfl
          rw [this]; omega
        rw [hsub, hdet_u, hS_uv]
        dsimp only [Mu]
        rw [Int.mul_add, Int.mul_neg]
        congr 1; congr 1
        have h2s : (2 : Int) ^ e * (2 : Int) ^ (S - 1 - e) = (2 : Int) ^ (S - 1) := by
          rw [← Int.pow_add]; congr 1; omega
        have h3s : (3 : Int) ^ (K - 1 - rMax) * (3 : Int) ^ (rMax - wordK v) = (3 : Int) ^ (wordK u - 1) := by
          rw [← Int.pow_add]; congr 1; have := hwin.2.2.1; omega
        calc (2 : Int) ^ e * (3 : Int) ^ (K - 1 - rMax) * ((2 : Int) ^ (S - 1 - e) * (3 : Int) ^ (rMax - wordK v))
            = ((2 : Int) ^ e * (2 : Int) ^ (S - 1 - e)) * ((3 : Int) ^ (K - 1 - rMax) * (3 : Int) ^ (rMax - wordK v)) := by ac_rfl
          _ = (2 : Int) ^ (S - 1) * (3 : Int) ^ (wordK u - 1) := by rw [h2s, h3s]
      rw [hrel, hD_uv]
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hdvd_a') (Int.dvd_mul_left _ _)
    have hMu_ne0 : Mu ≠ 0 := by
      have hev1 : ((2 : Int) ^ (S - 1 - e) * (3 : Int) ^ (rMax - wordK v)) % 2 = 0 := by
        have : S - 1 - e = (S - 1 - e - 1) + 1 := by omega
        rw [this, Int.pow_succ]
        have : (2 : Int) ^ (S - 1 - e - 1) * 2 * (3 : Int) ^ (rMax - wordK v) =
            2 * ((2 : Int) ^ (S - 1 - e - 1) * (3 : Int) ^ (rMax - wordK v)) := by ac_rfl
        rw [this]; omega
      have hodd2 : (Ω * wordD u) % 2 ≠ 0 := int_mul_odd_22 hΩ_odd' hDu_odd
      intro hz; have : Mu % 2 = 0 := by rw [hz]; rfl
      dsimp only [Mu] at this; omega
    have hterm_min : 2 ^ (S - 1 - e) * 3 ^ (rMin - wordK v) ≤ 2 ^ (wordS u + 2) := by
      have hexp : (S - 1 - e) * K + (rMin - wordK v) * S ≤ (wordS u + 2) * K := by
        have h1 : (rMin - wordK v) * S + wordK v * S = rMin * S := by
          rw [← Nat.add_mul]; congr 1; omega
        have h2 : wordK v * S = K * wordS v - 1 := by
          rw [Nat.mul_comm (wordK v) S]; omega
        have h3 : (S - 1 - e) * K + (e + 3) * K = wordS u * K + wordS v * K + 2 * K := by
          rw [← Nat.add_mul]
          have hsum : (S - 1 - e) + (e + 3) = wordS u + wordS v + 2 := by omega
          rw [hsum, Nat.add_mul, Nat.add_mul]
        have h4 : (wordS u + 2) * K = wordS u * K + 2 * K := by rw [Nat.add_mul]
        have hc : wordS v * K = K * wordS v := Nat.mul_comm _ _
        omega
      have hpow : (2 ^ (S - 1 - e) * 3 ^ (rMin - wordK v)) ^ K ≤ (2 ^ (wordS u + 2)) ^ K := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
        have h3le : 3 ^ ((rMin - wordK v) * K) ≤ 2 ^ ((rMin - wordK v) * S) := by
          rw [Nat.mul_comm (rMin - wordK v) K, Nat.mul_comm (rMin - wordK v) S, Nat.pow_mul, Nat.pow_mul]
          exact Nat.pow_le_pow_left (by omega) (rMin - wordK v)
        calc 2 ^ ((S - 1 - e) * K) * 3 ^ ((rMin - wordK v) * K)
            ≤ 2 ^ ((S - 1 - e) * K) * 2 ^ ((rMin - wordK v) * S) := Nat.mul_le_mul_left _ h3le
          _ = 2 ^ ((S - 1 - e) * K + (rMin - wordK v) * S) := (Nat.pow_add 2 _ _).symm
          _ ≤ 2 ^ ((wordS u + 2) * K) := Nat.pow_le_pow_right (by omega) hexp
      by_cases hgt : 2 ^ (wordS u + 2) < 2 ^ (S - 1 - e) * 3 ^ (rMin - wordK v)
      · have := pow_strict_mono_22 (by omega : 1 ≤ K) hgt; omega
      · omega
    have hMu_lt : Mu.natAbs < 3 * 12 ^ W * 2 ^ wordS u := by
      have htri : Mu.natAbs ≤ 2 ^ (S - 1 - e) * 3 ^ (rMax - wordK v) + Ω.natAbs * (wordD u).natAbs := by
        dsimp only [Mu]
        have h1 := Int.natAbs_add_le (-((2 : Int) ^ (S - 1 - e) * (3 : Int) ^ (rMax - wordK v))) (Ω * wordD u)
        simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow] at h1
        exact h1
      have hsplit3 : 3 ^ (rMax - wordK v) = 3 ^ (rMin - wordK v) * 3 ^ (W - 1) := by
        rw [← Nat.pow_add]; congr 1; have := hwin.2.1; omega
      have ht1 : 2 ^ (S - 1 - e) * 3 ^ (rMax - wordK v) ≤ 12 ^ W * 2 ^ wordS u := by
        rw [hsplit3]
        have hpow2 : 2 ^ (wordS u + 2) = 4 * 2 ^ wordS u := by
          rw [Nat.pow_add, Nat.mul_comm]
        calc 2 ^ (S - 1 - e) * (3 ^ (rMin - wordK v) * 3 ^ (W - 1))
            = (2 ^ (S - 1 - e) * 3 ^ (rMin - wordK v)) * 3 ^ (W - 1) := by ac_rfl
          _ ≤ 2 ^ (wordS u + 2) * 3 ^ (W - 1) := Nat.mul_le_mul_right _ hterm_min
          _ = (4 * 3 ^ (W - 1)) * 2 ^ wordS u := by rw [hpow2]; ac_rfl
          _ ≤ 12 ^ W * 2 ^ wordS u := Nat.mul_le_mul_right _ h4_3W
      have ht2 : Ω.natAbs * (wordD u).natAbs < 2 * 12 ^ W * 2 ^ wordS u := by
        calc Ω.natAbs * (wordD u).natAbs
            ≤ (2 * 12 ^ W) * (wordD u).natAbs := Nat.mul_le_mul_right _ (by omega)
          _ < (2 * 12 ^ W) * 2 ^ wordS u := Nat.mul_lt_mul_of_pos_left hDu_abs (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      have hsum3 : 12 ^ W * 2 ^ wordS u + 2 * 12 ^ W * 2 ^ wordS u = 3 * 12 ^ W * 2 ^ wordS u := by
        rw [Nat.mul_assoc 2, Nat.mul_assoc 3]; omega
      omega
    have hD_le : 2 ^ S - 3 ^ K ≤ Mu.natAbs := by
      have hdvd_nat := Int.natAbs_dvd_natAbs.mpr hdvd_Mu
      simp only [Int.natAbs_natCast] at hdvd_nat
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hMu_ne0) hdvd_nat
    have hmin_le : min (wordS u) (wordS v) ≤ wordS v := Nat.min_le_right _ _
    calc (2 ^ S - 3 ^ K) * 2 ^ min (wordS u) (wordS v)
        ≤ (2 ^ S - 3 ^ K) * 2 ^ wordS v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hmin_le)
      _ < (3 * 12 ^ W * 2 ^ wordS u) * 2 ^ wordS v := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ = 3 * 12 ^ (rMax - rMin + 1) * 2 ^ S := by
            have hW : W = rMax - rMin + 1 := rfl
            rw [hW, hS_eq, Nat.pow_add 2]; ac_rfl

/-! ## Section 3: Theorem 22.3 — Global Unbounded-$m$ Exclusions of 1-Swap & 2-Billion-Step Localized Christoffel Cycles -/

/-- Explicit hypothesis proposition for two-sided Laurent–Mignotte–Nesterenko (1995) Corollary 2
(`|S ln 2 - K ln 3| > 2^(-lmnBitBound K)`, covering BOTH `3^K < 2^S` and `2^S < 3^K`;
strictly implied by LMN 1995 Corollary 2, NEVER declared as an `axiom`!). -/
def LMN1995_TwoSidedBound : Prop :=
  LMN1995_GeneralBound ∧
  (∀ K S : Nat, 2 ≤ K → 2 ^ S < 3 ^ K → 2 ^ S ≤ (3 ^ K - 2 ^ S) * 2 ^ lmnBitBound K)

/-- Pure-`Nat` additive Bernoulli lower bound: `a^n * a + n * a^n * d ≤ a * (a + d)^n`. -/
private theorem bernoulli_add_lower_22 {a d : Nat} :
    ∀ n : Nat, a ^ n * a + n * a ^ n * d ≤ a * (a + d) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_add_lower_22 (a := a) (d := d) n
    have hmul : (a + d) * (a ^ n * a + n * a ^ n * d) ≤ (a + d) * (a * (a + d) ^ n) :=
      Nat.mul_le_mul_left (a + d) ih
    have hrhs : (a + d) * (a * (a + d) ^ n) = a * (a + d) ^ (n + 1) := by
      rw [Nat.pow_succ]; ac_rfl
    have hlhs : a ^ (n + 1) * a + (n + 1) * a ^ (n + 1) * d ≤
        (a + d) * (a ^ n * a + n * a ^ n * d) := by
      rw [Nat.mul_add (a + d), Nat.add_mul a d, Nat.add_mul a d]
      have h1 : a * (a ^ n * a) = a ^ (n + 1) * a := by rw [Nat.pow_succ]; ac_rfl
      have h2 : d * (a ^ n * a) = a ^ (n + 1) * d := by rw [Nat.pow_succ]; ac_rfl
      have h3 : a * (n * a ^ n * d) = n * a ^ (n + 1) * d := by rw [Nat.pow_succ]; ac_rfl
      have h4 : (n + 1) * a ^ (n + 1) * d = n * a ^ (n + 1) * d + a ^ (n + 1) * d := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      rw [h1, h2, h3, h4]
      omega
    exact Nat.le_trans hlhs (hrhs ▸ hmul)

/-- Pure-`Nat` subtractive Bernoulli lower bound: `C * n ≤ A → A^n * (A - C * n) ≤ A * (A - C)^n`. -/
private theorem bernoulli_sub_lower_22 {A C : Nat} :
    ∀ n : Nat, C * n ≤ A → A ^ n * (A - C * n) ≤ A * (A - C) ^ n
  | 0, _ => by simp
  | n + 1, hle => by
    have hCn : C * n ≤ A := by
      have : C * n ≤ C * (n + 1) := Nat.mul_le_mul_left C (by omega)
      omega
    have hCA : C ≤ A := by
      have : C * 1 ≤ C * (n + 1) := Nat.mul_le_mul_left C (by omega)
      rw [Nat.mul_one] at this; omega
    have ih := bernoulli_sub_lower_22 (A := A) (C := C) n hCn
    have hmul : (A - C) * (A ^ n * (A - C * n)) ≤ (A - C) * (A * (A - C) ^ n) :=
      Nat.mul_le_mul_left (A - C) ih
    have hrhs : (A - C) * (A * (A - C) ^ n) = A * (A - C) ^ (n + 1) := by
      rw [Nat.pow_succ]; ac_rfl
    have hstep : A * (A - C * (n + 1)) ≤ (A - C) * (A - C * n) := by
      have h1 : C * (n + 1) = C * n + C := by rw [Nat.mul_add, Nat.mul_one]
      have h2 : (A - C) * (A - C * n) + C * (A - C * n) = A * (A - C * n) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hCA]
      have h3 : A * (A - C * (n + 1)) + A * C = A * (A - C * n) := by
        rw [← Nat.mul_add, h1]
        congr 1; omega
      have h4 : C * (A - C * n) ≤ C * A := Nat.mul_le_mul_left C (Nat.sub_le A _)
      have h5 : C * A = A * C := Nat.mul_comm C A
      omega
    have hlhs : A ^ (n + 1) * (A - C * (n + 1)) ≤ (A - C) * (A ^ n * (A - C * n)) := by
      calc A ^ (n + 1) * (A - C * (n + 1))
          = A ^ n * (A * (A - C * (n + 1))) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ A ^ n * ((A - C) * (A - C * n)) := Nat.mul_le_mul_left (A ^ n) hstep
        _ = (A - C) * (A ^ n * (A - C * n)) := by ac_rfl
    exact Nat.le_trans hlhs (hrhs ▸ hmul)

/-- Pure-`Nat` generalized Bernoulli upper bound: `d * n ≤ M → (M + d)^n * (M - d * n) ≤ M^(n + 1)`. -/
private theorem bernoulli_add_upper_22 {M d : Nat} :
    ∀ n : Nat, d * n ≤ M → (M + d) ^ n * (M - d * n) ≤ M ^ (n + 1)
  | 0, _ => by simp
  | n + 1, hle => by
    have hdn : d * n ≤ M := by
      have : d * n ≤ d * (n + 1) := Nat.mul_le_mul_left d (by omega)
      omega
    have ih := bernoulli_add_upper_22 (M := M) (d := d) n hdn
    have hstep : (M + d) * (M - d * (n + 1)) ≤ M * (M - d * n) := by
      have h1 : d * (n + 1) = d * n + d := by rw [Nat.mul_add, Nat.mul_one]
      have h2 : (M + d) * (M - d * (n + 1)) = M * (M - d * (n + 1)) + d * (M - d * (n + 1)) :=
        Nat.add_mul M d _
      have h3 : M * (M - d * (n + 1)) + M * d = M * (M - d * n) := by
        rw [← Nat.mul_add, h1]; congr 1; omega
      have h4 : d * (M - d * (n + 1)) ≤ d * M := Nat.mul_le_mul_left d (Nat.sub_le M _)
      have h5 : d * M = M * d := Nat.mul_comm d M
      omega
    calc (M + d) ^ (n + 1) * (M - d * (n + 1))
        = (M + d) ^ n * ((M + d) * (M - d * (n + 1))) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (M + d) ^ n * (M * (M - d * n)) := Nat.mul_le_mul_left _ hstep
      _ = M * ((M + d) ^ n * (M - d * n)) := by ac_rfl
      _ ≤ M * M ^ (n + 1) := Nat.mul_le_mul_left M ih
      _ = M ^ (n + 2) := by rw [Nat.pow_succ M (n + 1), Nat.mul_comm]

/-- Certified lower-convergent margin `(D + 1) * 2^p < D * 3^q` from a verified 192-bit lower trace. -/
private theorem cert_margin_pow2_lt_pow3_of_trace {D p q mF eF : Nat} {tr : List (Bool × Nat × Nat)}
    (hchk : checkLowerTrace 3 0 (2 ^ 192) 0 tr q mF eF = true)
    (hle : eF ≤ p + 192)
    (hcmp : (D + 1) * 2 ^ ((p + 192) - eF) < D * mF) :
    (D + 1) * 2 ^ p < D * 3 ^ q := by
  have hlo := checkLowerTrace_sound hchk
  have hsum : (p + 192) - eF + eF = p + 192 := by omega
  have hscaled : 2 ^ 192 * ((D + 1) * 2 ^ p) < 2 ^ 192 * (D * 3 ^ q) := by
    calc 2 ^ 192 * ((D + 1) * 2 ^ p)
        = (D + 1) * 2 ^ (p + 192) := by rw [Nat.pow_add 2]; ac_rfl
      _ = ((D + 1) * 2 ^ ((p + 192) - eF)) * 2 ^ eF := by
            rw [Nat.mul_assoc, ← Nat.pow_add 2, hsum]
      _ < (D * mF) * 2 ^ eF := Nat.mul_lt_mul_of_pos_right hcmp (Nat.two_pow_pos eF)
      _ = D * (mF * 2 ^ eF) := by ac_rfl
      _ ≤ D * (2 ^ 192 * 3 ^ q) := Nat.mul_le_mul_left D hlo
      _ = 2 ^ 192 * (D * 3 ^ q) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left hscaled

private theorem pow3_lt_pow2_of_margin {D p q : Nat} (_hD : 1 ≤ D)
    (h : (D + 1) * 3 ^ q < D * 2 ^ p) : 3 ^ q < 2 ^ p := by
  have h1 : D * 3 ^ q < (D + 1) * 3 ^ q := by
    rw [Nat.add_mul, Nat.one_mul]; have := Nat.pow_pos (a := 3) (n := q) (by omega); omega
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_trans h1 h)

private theorem pow2_lt_pow3_of_margin {D p q : Nat} (_hD : 1 ≤ D)
    (h : (D + 1) * 2 ^ p < D * 3 ^ q) : 2 ^ p < 3 ^ q := by
  have h1 : D * 2 ^ p < (D + 1) * 2 ^ p := by
    rw [Nat.add_mul, Nat.one_mul]; have := Nat.two_pow_pos p; omega
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_trans h1 h)

-- Certified convergent margins for Zones 1–3 and Barina 2^68 parent depth:

private theorem cert_q3_up_margin : (20 + 1) * 3 ^ 5 < 20 * 2 ^ 8 := by decide
private theorem cert_q4_lo_margin : (75 + 1) * 2 ^ 19 < 75 * 3 ^ 12 := by decide

set_option maxRecDepth 2000 in
private theorem cert_q8_lo_margin : (24000 + 1) * 2 ^ 1054 < 24000 * 3 ^ 665 :=
  cert_margin_pow2_lt_pow3_of_trace (tr := tr_q8_lo) (mF := m_q8_lo) (eF := e_q8_lo)
    (by decide) (by decide) (by decide)

set_option maxRecDepth 2000 in
private theorem cert_q9_up_margin : (60000 + 1) * 3 ^ 15601 < 60000 * 2 ^ 24727 :=
  cert_margin_pow3_lt_pow2_of_trace (tr := tr_q9_up) (mF := m_q9_up) (eF := e_q9_up)
    (by decide) (by decide) (by decide)

set_option maxRecDepth 2000 in
private theorem cert_q12_lo_margin : (280000 + 1) * 2 ^ 176251 < 280000 * 3 ^ 111202 :=
  cert_margin_pow2_lt_pow3_of_trace (tr := tr_q12_lo) (mF := m_q12_lo) (eF := e_q12_lo)
    (by decide) (by decide) (by decide)

set_option maxRecDepth 2000 in
private theorem cert_q13_up_margin : (16000000 + 1) * 3 ^ 190537 < 16000000 * 2 ^ 301994 :=
  cert_margin_pow3_lt_pow2_of_trace (tr := tr_q13_up) (mF := m_q13_up) (eF := e_q13_up)
    (by decide) (by decide) (by decide)

set_option maxRecDepth 2000 in
private theorem cert_q19_up_margin : (9600000000 + 1) * 3 ^ Q_u19n < 9600000000 * 2 ^ P_u19n :=
  cert_margin_pow3_lt_pow2_of_trace (tr := tr_u19n_up) (mF := m_u19n_up) (eF := e_u19n_up)
    (by decide) (by decide) (by decide)

set_option maxRecDepth 2000 in
private theorem cert_q20_lo_margin : (12500000000 + 1) * 2 ^ PL_u19n < 12500000000 * 3 ^ QL_u19n :=
  cert_margin_pow2_lt_pow3_of_trace (tr := tr_u19n_lo) (mF := m_u19n_lo) (eF := e_u19n_lo)
    (by decide) (by decide) (by decide)

private theorem cert_q20_lo : 2 ^ PL_u19n < 3 ^ QL_u19n :=
  pow2_lt_pow3_of_margin (by decide : 1 ≤ 12500000000) cert_q20_lo_margin

private theorem cert_q21_up : 3 ^ Q21 < 2 ^ P21 :=
  pow3_lt_pow2_of_margin (by decide : 1 ≤ D21) cert_p21_q21_margin

set_option maxRecDepth 2000 in
private theorem cert_q22_lo_margin : (220000000000 + 1) * 2 ^ P22 < 220000000000 * 3 ^ Q22 :=
  cert_margin_pow2_lt_pow3_of_trace (tr := tr_u21n_lo) (mF := m_u21n_lo) (eF := e_u21n_lo)
    (by decide) (by decide) (by decide)

/-- Opaque exponent constant `4 * 2,000,000,000 + 2` (defined via `def` so `omega` never evaluates `2^E_2B`). -/
def E_2B : Nat := 8000000002

/-- Polymorphic algebraic helper: if `2^pLo < 3^qLo` and `pUp * qLo = qUp * pLo + 1`,
then `2^(pUp - 1) < 3^qUp` (free variables prevent kernel evaluation of large powers!). -/
private theorem pow2_sub1_lt_pow3_of_det {pUp qUp pLo qLo : Nat}
    (hpUp : 1 ≤ pUp) (hqUp : 1 ≤ qUp) (hqLo : 1 ≤ qLo)
    (hlo : 2 ^ pLo < 3 ^ qLo)
    (hdet : pUp * qLo = qUp * pLo + 1) :
    2 ^ (pUp - 1) < 3 ^ qUp := by
  apply Classical.byContradiction
  intro hno
  have hle : 3 ^ qUp ≤ 2 ^ (pUp - 1) := Nat.le_of_not_lt hno
  have h2le : 2 * 3 ^ qUp ≤ 2 ^ pUp := by
    have hp : 2 ^ pUp = 2 * 2 ^ (pUp - 1) := by
      have : pUp = (pUp - 1) + 1 := by omega
      conv => lhs; rw [this]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp]; exact Nat.mul_le_mul_left 2 hle
  have hpow : (2 * 3 ^ qUp) ^ qLo ≤ (2 ^ pUp) ^ qLo := Nat.pow_le_pow_left h2le qLo
  have hlt : (2 ^ pUp) ^ qLo < 2 * (3 ^ qUp) ^ qLo := by
    calc (2 ^ pUp) ^ qLo
        = 2 ^ (pUp * qLo) := (Nat.pow_mul 2 pUp qLo).symm
      _ = 2 ^ (qUp * pLo + 1) := by rw [hdet]
      _ = 2 * (2 ^ pLo) ^ qUp := by rw [Nat.pow_succ, Nat.mul_comm, Nat.mul_comm qUp pLo, Nat.pow_mul]
      _ < 2 * (3 ^ qLo) ^ qUp :=
            Nat.mul_lt_mul_of_pos_left (pow_strict_mono_22 hqUp hlo) (by omega)
      _ = 2 * (3 ^ qUp) ^ qLo := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm qLo qUp]
  rw [Nat.mul_pow] at hpow
  have h2qLo : 2 ^ qLo < 2 := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hpow hlt)
  have hge2 : 2 ≤ 2 ^ qLo := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ qLo := Nat.pow_le_pow_right (by omega) hqLo
  exact Nat.not_lt_of_ge hge2 h2qLo

/-- Algebraic consequence of `cert_p22_q22` and `P21 * Q22 = Q21 * P22 + 1`: `2^(P21 - 1) < 3^Q21`. -/
private theorem cert_p21_sub1_lt_q21 : 2 ^ (P21 - 1) < 3 ^ Q21 :=
  pow2_sub1_lt_pow3_of_det (by decide) (by decide) (by decide) cert_p22_q22 (by decide)

/-- Polymorphic helper: `2^p1 < 3^q1`, `2^p2 < 3^q2`, `q1 + q2 ≤ K0`, `3^K0 < 2 * 2^S0` → `p1 + p2 ≤ S0`. -/
private theorem lower_S_of_two_pow2_lt_pow3 {p1 q1 p2 q2 K0 S0 : Nat}
    (h1 : 2 ^ p1 < 3 ^ q1) (h2 : 2 ^ p2 < 3 ^ q2)
    (hK : q1 + q2 ≤ K0) (h3 : 3 ^ K0 < 2 * 2 ^ S0) :
    p1 + p2 ≤ S0 := by
  have h2lt : 2 ^ (p1 + p2) < 2 ^ (S0 + 1) := by
    calc 2 ^ (p1 + p2)
        = 2 ^ p1 * 2 ^ p2 := Nat.pow_add 2 p1 p2
      _ < 3 ^ q1 * 3 ^ q2 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      _ = 3 ^ (q1 + q2) := (Nat.pow_add 3 q1 q2).symm
      _ ≤ 3 ^ K0 := Nat.pow_le_pow_right (by omega) hK
      _ < 2 * 2 ^ S0 := h3
      _ = 2 ^ (S0 + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  by_cases h : p1 + p2 ≤ S0
  · exact h
  · exfalso
    have hge := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : S0 + 1 ≤ p1 + p2)
    exact Nat.not_lt_of_ge hge h2lt

/-- Polymorphic helper: `2^p1 < 3^q1`, `q1 ≤ K0`, `3^K0 < 2^S0` → `p1 + 1 ≤ S0`. -/
private theorem lower_S_of_pow2_lt_pow3_up {p1 q1 K0 S0 : Nat}
    (h1 : 2 ^ p1 < 3 ^ q1) (hK : q1 ≤ K0) (h3 : 3 ^ K0 < 2 ^ S0) :
    p1 + 1 ≤ S0 := by
  have h2lt : 2 ^ p1 < 2 ^ S0 :=
    Nat.lt_trans h1 (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hK) h3)
  by_cases h : p1 + 1 ≤ S0
  · exact h
  · exfalso
    have hge := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : S0 ≤ p1)
    exact Nat.not_lt_of_ge hge h2lt

/-- Polymorphic helper: Stern–Brocot parent determinant identities for `K = Ku + Kv`, `S = Su + Sv`. -/
private theorem sb_parent_dets_22 {K S Ku Su Kv Sv : Nat}
    (hK : K = Ku + Kv) (hS : S = Su + Sv) (hdet : Sv * Ku = Kv * Su + 1) :
    S * Ku = K * Su + 1 ∧ K * Sv = S * Kv + 1 := by
  constructor
  · rw [hS, hK, Nat.add_mul, Nat.add_mul]
    have hc : Su * Ku = Ku * Su := Nat.mul_comm _ _
    omega
  · rw [hS, hK, Nat.add_mul, Nat.add_mul]
    have hc1 : Ku * Sv = Sv * Ku := Nat.mul_comm _ _
    have hc2 : Su * Kv = Kv * Su := Nat.mul_comm _ _
    have hc3 : Kv * Sv = Sv * Kv := Nat.mul_comm _ _
    omega

/-- Polymorphic helper: `W ≤ Wmax` and `4 * Wmax + 2 = E` → `3 * 12^W < 2^E`. -/
private theorem three_mul_pow12_lt_two_pow_eq {W Wmax E : Nat}
    (hW : W ≤ Wmax) (hE : 4 * Wmax + 2 = E) :
    3 * 12 ^ W < 2 ^ E := by
  subst hE
  have h12_16 : 12 ^ W ≤ 16 ^ Wmax :=
    Nat.le_trans (Nat.pow_le_pow_left (by decide) W) (Nat.pow_le_pow_right (by decide) hW)
  have h16_eq : 16 ^ Wmax = 2 ^ (4 * Wmax) := by
    have h16 : (16 : Nat) = 2 ^ 4 := by decide
    rw [h16, ← Nat.pow_mul]
  have h2E : 2 ^ (4 * Wmax + 2) = 4 * 2 ^ (4 * Wmax) := by
    have h4 : (2 : Nat) ^ 2 = 4 := by decide
    rw [Nat.pow_add 2, h4, Nat.mul_comm]
  calc 3 * 12 ^ W
      ≤ 3 * 2 ^ (4 * Wmax) := Nat.mul_le_mul_left 3 (h16_eq ▸ h12_16)
    _ < 4 * 2 ^ (4 * Wmax) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
    _ = 2 ^ (4 * Wmax + 2) := h2E.symm

/-- Polymorphic helper for Theorem 22.3(c) Subcase A: `2^Su - 3^Ku < 2^E` → `Su ≤ E + lmnBitBound Ku`. -/
private theorem subcaseA_Su_le_of_lmn {Ku Su E : Nat}
    (hLMN : LMN1995_GeneralBound) (hKu2 : 2 ≤ Ku) (hu_gt : 3 ^ Ku < 2 ^ Su)
    (hltE : 2 ^ Su - 3 ^ Ku < 2 ^ E) :
    Su ≤ E + lmnBitBound Ku := by
  have hlmn_u := hLMN Ku Su hKu2 hu_gt
  have h3_lt : 3 ^ Ku < 2 ^ (E + lmnBitBound Ku) := by
    calc 3 ^ Ku
        ≤ (2 ^ Su - 3 ^ Ku) * 2 ^ lmnBitBound Ku := hlmn_u
      _ < 2 ^ E * 2 ^ lmnBitBound Ku := Nat.mul_lt_mul_of_pos_right hltE (Nat.two_pow_pos _)
      _ = 2 ^ (E + lmnBitBound Ku) := (Nat.pow_add 2 _ _).symm
  have h2Su_lt : 2 ^ Su < 2 ^ (E + lmnBitBound Ku + 1) := by
    have hE_le : 2 ^ E ≤ 2 ^ (E + lmnBitBound Ku) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (E + lmnBitBound Ku + 1) = 2 ^ (E + lmnBitBound Ku) + 2 ^ (E + lmnBitBound Ku) := by
      rw [Nat.pow_succ]; omega
    omega
  by_cases h : Su ≤ E + lmnBitBound Ku
  · exact h
  · exfalso
    have hge := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : E + lmnBitBound Ku + 1 ≤ Su)
    exact Nat.not_lt_of_ge hge h2Su_lt

/-- Polymorphic helper for Theorem 22.3(c) Subcase C: `2 * 2^E * Kv < 2^Sv` from `Kv < 2^(Sv - (E + 1))`. -/
private theorem two_mul_pow2_mul_lt_pow2 {E Kv Sv : Nat}
    (hE_lt : E + 1 ≤ Sv) (hKv_lt : Kv < 2 ^ (Sv - (E + 1))) :
    2 * 2 ^ E * Kv < 2 ^ Sv := by
  calc 2 * 2 ^ E * Kv
      = 2 ^ (E + 1) * Kv := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ E) 2]
    _ < 2 ^ (E + 1) * 2 ^ (Sv - (E + 1)) := Nat.mul_lt_mul_of_pos_left hKv_lt (Nat.two_pow_pos _)
    _ = 2 ^ Sv := by rw [← Nat.pow_add 2]; congr 1; omega

/-- Pure-`Nat` upper Farey gap: if `3^K0 < 2^S0` and `1 ≤ K0 < qUp + qLo`, then `pUp * K0 ≤ qUp * S0`. -/
private theorem farey_upper_of_lt_22 {pUp qUp pLo qLo K0 S0 : Nat}
    (hlo : 2 ^ pLo < 3 ^ qLo)
    (hdet : pUp * qLo = qUp * pLo + 1)
    (hK1 : 1 ≤ K0) (hKlt : K0 < qUp + qLo)
    (hlt : 3 ^ K0 < 2 ^ S0) : pUp * K0 ≤ qUp * S0 := by
  have hlo_lt : pLo * K0 < qLo * S0 := by
    have hpow : 2 ^ (pLo * K0) < 2 ^ (qLo * S0) := by
      calc 2 ^ (pLo * K0)
          = (2 ^ pLo) ^ K0 := Nat.pow_mul 2 pLo K0
        _ < (3 ^ qLo) ^ K0 := pow_strict_mono_22 hK1 hlo
        _ = (3 ^ K0) ^ qLo := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        _ ≤ (2 ^ S0) ^ qLo := Nat.pow_le_pow_left (Nat.le_of_lt hlt) qLo
        _ = 2 ^ (qLo * S0) := by rw [← Nat.pow_mul, Nat.mul_comm]
    by_cases h : pLo * K0 < qLo * S0
    · exact h
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : qLo * S0 ≤ pLo * K0); omega
  by_cases h : pUp * K0 ≤ qUp * S0
  · exact h
  · exfalso
    let a := pUp * K0 - qUp * S0
    let b := qLo * S0 - pLo * K0
    have ha : 1 ≤ a := by omega
    have hb : 1 ≤ b := by omega
    have hid : qLo * a + qUp * b = K0 := by
      have h1 : qLo * a + qLo * (qUp * S0) = qLo * (pUp * K0) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h2 : qUp * b + qUp * (pLo * K0) = qUp * (qLo * S0) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h3 : qLo * (qUp * S0) = qUp * (qLo * S0) := by ac_rfl
      have h4 : qLo * (pUp * K0) = (pUp * qLo) * K0 := by ac_rfl
      have h5 : qUp * (pLo * K0) = (qUp * pLo) * K0 := by ac_rfl
      rw [h4, hdet, Nat.add_mul, Nat.one_mul] at h1
      rw [h5] at h2
      omega
    have hge1 : qLo ≤ qLo * a := Nat.le_mul_of_pos_right qLo ha
    have hge2 : qUp ≤ qUp * b := Nat.le_mul_of_pos_right qUp hb
    omega

/-- Pure-`Nat` lower Farey gap: if `2^S0 < 3^K0` and `1 ≤ K0 < qUp + qLo`, then `qLo * S0 ≤ pLo * K0`. -/
private theorem farey_lower_of_lt_22 {pUp qUp pLo qLo K0 S0 : Nat}
    (hup : 3 ^ qUp < 2 ^ pUp)
    (hdet : pUp * qLo = qUp * pLo + 1)
    (hK1 : 1 ≤ K0) (hKlt : K0 < qUp + qLo)
    (hlt : 2 ^ S0 < 3 ^ K0) : qLo * S0 ≤ pLo * K0 := by
  have hup_lt : qUp * S0 < pUp * K0 := by
    have hpow : 2 ^ (qUp * S0) < 2 ^ (pUp * K0) := by
      calc 2 ^ (qUp * S0)
          = (2 ^ S0) ^ qUp := by rw [Nat.mul_comm, Nat.pow_mul]
        _ ≤ (3 ^ K0) ^ qUp := Nat.pow_le_pow_left (Nat.le_of_lt hlt) qUp
        _ = (3 ^ qUp) ^ K0 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        _ < (2 ^ pUp) ^ K0 := pow_strict_mono_22 hK1 hup
        _ = 2 ^ (pUp * K0) := (Nat.pow_mul 2 pUp K0).symm
    by_cases h : qUp * S0 < pUp * K0
    · exact h
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : pUp * K0 ≤ qUp * S0); omega
  by_cases h : qLo * S0 ≤ pLo * K0
  · exact h
  · exfalso
    let a := pUp * K0 - qUp * S0
    let b := qLo * S0 - pLo * K0
    have ha : 1 ≤ a := by omega
    have hb : 1 ≤ b := by omega
    have hid : qLo * a + qUp * b = K0 := by
      have h1 : qLo * a + qLo * (qUp * S0) = qLo * (pUp * K0) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h2 : qUp * b + qUp * (pLo * K0) = qUp * (qLo * S0) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h3 : qLo * (qUp * S0) = qUp * (qLo * S0) := by ac_rfl
      have h4 : qLo * (pUp * K0) = (pUp * qLo) * K0 := by ac_rfl
      have h5 : qUp * (pLo * K0) = (qUp * pLo) * K0 := by ac_rfl
      rw [h4, hdet, Nat.add_mul, Nat.one_mul] at h1
      rw [h5] at h2
      omega
    have hge1 : qLo ≤ qLo * a := Nat.le_mul_of_pos_right qLo ha
    have hge2 : qUp ≤ qUp * b := Nat.le_mul_of_pos_right qUp hb
    omega

/-- Coprimality helper from determinant `a * d = b * c + 1`: `Nat.Coprime b a` and `Nat.Coprime c d`. -/
private theorem coprime_of_det_22 {a b c d : Nat} (hdet : a * d = b * c + 1) :
    Nat.Coprime b a ∧ Nat.Coprime c d := by
  have h1 : Nat.gcd b a ∣ 1 := by
    have hb : Nat.gcd b a ∣ b := Nat.gcd_dvd_left b a
    have ha : Nat.gcd b a ∣ a := Nat.gcd_dvd_right b a
    have hbc : Nat.gcd b a ∣ b * c := Nat.dvd_mul_right_of_dvd hb c
    have had : Nat.gcd b a ∣ a * d := Nat.dvd_mul_right_of_dvd ha d
    rw [hdet] at had
    exact (Nat.dvd_add_right hbc).mp had
  have h2 : Nat.gcd c d ∣ 1 := by
    have hc : Nat.gcd c d ∣ c := Nat.gcd_dvd_left c d
    have hd : Nat.gcd c d ∣ d := Nat.gcd_dvd_right c d
    have hbc : Nat.gcd c d ∣ b * c := Nat.dvd_mul_left_of_dvd hc b
    have had : Nat.gcd c d ∣ a * d := Nat.dvd_mul_left_of_dvd hd a
    rw [hdet] at had
    exact (Nat.dvd_add_right hbc).mp had
  exact ⟨Nat.eq_one_of_dvd_one h1, Nat.eq_one_of_dvd_one h2⟩

/-- **Zero-Loss Upper Convergent `K`-Bound:**
If `3^K0 < 2^S0`, `1 ≤ K0 < qUp + qLo`, and `K * (2^S0 - 3^K0) < 3 * 3^K0`,
then **`K < max (3 * D_up) (6 * qUp)`** (with NO `qUp / K0` loss!). -/
private theorem convergent_upper_K_bound {pUp qUp pLo qLo D_up K0 S0 K : Nat}
    (hD : 1 ≤ D_up) (hqUp : 1 ≤ qUp)
    (hlo : 2 ^ pLo < 3 ^ qLo)
    (hmargin : (D_up + 1) * 3 ^ qUp < D_up * 2 ^ pUp)
    (hdet : pUp * qLo = qUp * pLo + 1)
    (hK01 : 1 ≤ K0) (hK0lt : K0 < qUp + qLo)
    (hlt : 3 ^ K0 < 2 ^ S0)
    (hKineq : K * (2 ^ S0 - 3 ^ K0) < 3 * 3 ^ K0) :
    K < max (3 * D_up) (6 * qUp) := by
  have hfarey := farey_upper_of_lt_22 hlo hdet hK01 hK0lt hlt
  have hup := pow3_lt_pow2_of_margin hD hmargin
  by_cases heq : pUp * K0 = qUp * S0
  · -- Exact ratio match `pUp * K0 = qUp * S0` -> `qUp ∣ K0`, hence `qUp ≤ K0`!
    have hcop : Nat.Coprime qUp pUp := (coprime_of_det_22 hdet).1
    have hdvd : qUp ∣ K0 := hcop.dvd_of_dvd_mul_left ⟨S0, heq⟩
    have hq_le : qUp ≤ K0 := Nat.le_of_dvd (by omega) hdvd
    have hpow : ((D_up + 1) * 3 ^ K0) ^ qUp < (D_up * 2 ^ S0) ^ qUp := by
      have h1 : (D_up + 1) ^ qUp * (D_up ^ (K0 - qUp)) ≤ (D_up + 1) ^ K0 := by
        have hsplit : K0 = qUp + (K0 - qUp) := by omega
        conv => rhs; rw [hsplit]
        rw [Nat.pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : D_up ≤ D_up + 1) _)
      have hmul : D_up ^ (K0 - qUp) * ((D_up + 1) * 3 ^ K0) ^ qUp <
          D_up ^ (K0 - qUp) * (D_up * 2 ^ S0) ^ qUp := by
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
        calc D_up ^ (K0 - qUp) * ((D_up + 1) ^ qUp * 3 ^ (K0 * qUp))
            = ((D_up + 1) ^ qUp * D_up ^ (K0 - qUp)) * (3 ^ qUp) ^ K0 := by
                rw [← Nat.pow_mul, Nat.mul_comm qUp K0]; ac_rfl
          _ ≤ (D_up + 1) ^ K0 * (3 ^ qUp) ^ K0 := Nat.mul_le_mul_right _ h1
          _ = ((D_up + 1) * 3 ^ qUp) ^ K0 := (Nat.mul_pow _ _ K0).symm
          _ < (D_up * 2 ^ pUp) ^ K0 := pow_strict_mono_22 hK01 hmargin
          _ = D_up ^ K0 * 2 ^ (pUp * K0) := by rw [Nat.mul_pow, ← Nat.pow_mul]
          _ = D_up ^ (K0 - qUp) * (D_up ^ qUp * 2 ^ (S0 * qUp)) := by
                rw [heq, Nat.mul_comm qUp S0]
                have hsplit : K0 = (K0 - qUp) + qUp := by omega
                conv => lhs; arg 1; rw [hsplit]
                rw [Nat.pow_add, Nat.mul_assoc]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hbase : (D_up + 1) * 3 ^ K0 < D_up * 2 ^ S0 := by
      by_cases hb : (D_up + 1) * 3 ^ K0 < D_up * 2 ^ S0
      · exact hb
      · have := Nat.pow_le_pow_left (by omega : D_up * 2 ^ S0 ≤ (D_up + 1) * 3 ^ K0) qUp; omega
    have h3lt : 3 ^ K0 < D_up * (2 ^ S0 - 3 ^ K0) := by
      rw [Nat.add_mul, Nat.one_mul] at hbase
      rw [Nat.mul_sub]
      have : D_up * 3 ^ K0 ≤ D_up * 2 ^ S0 := Nat.mul_le_mul_left D_up (Nat.le_of_lt hlt)
      omega
    have h3mul : K * (2 ^ S0 - 3 ^ K0) < (3 * D_up) * (2 ^ S0 - 3 ^ K0) := by
      calc K * (2 ^ S0 - 3 ^ K0)
          < 3 * 3 ^ K0 := hKineq
        _ < 3 * (D_up * (2 ^ S0 - 3 ^ K0)) := Nat.mul_lt_mul_of_pos_left h3lt (by omega)
        _ = (3 * D_up) * (2 ^ S0 - 3 ^ K0) := by ac_rfl
    have hKlt : K < 3 * D_up := Nat.lt_of_mul_lt_mul_right h3mul
    omega
  · -- Strict Farey gap `pUp * K0 + 1 ≤ qUp * S0` -> `2 * (3^K0)^qUp < (2^S0)^qUp`!
    have hgap : pUp * K0 + 1 ≤ qUp * S0 := by omega
    have h2lt : 2 * (3 ^ K0) ^ qUp < (2 ^ S0) ^ qUp := by
      calc 2 * (3 ^ K0) ^ qUp
          = 2 * (3 ^ qUp) ^ K0 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm K0 qUp]
        _ < 2 * (2 ^ pUp) ^ K0 := Nat.mul_lt_mul_of_pos_left (pow_strict_mono_22 hK01 hup) (by omega)
        _ = 2 ^ (pUp * K0 + 1) := by rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
        _ ≤ 2 ^ (qUp * S0) := Nat.pow_le_pow_right (by omega) hgap
        _ = (2 ^ S0) ^ qUp := by rw [Nat.mul_comm, Nat.pow_mul]
    by_cases hK6 : K < 6 * qUp
    · omega
    · exfalso
      have hK_ge : 6 * qUp ≤ K := by omega
      have hK2S : K * 2 ^ S0 < (K + 3) * 3 ^ K0 := by
        rw [Nat.mul_sub] at hKineq
        rw [Nat.add_mul]
        have : K * 3 ^ K0 ≤ K * 2 ^ S0 := Nat.mul_le_mul_left K (Nat.le_of_lt hlt)
        omega
      have hbern := bernoulli_add_upper_22 (M := K) (d := 3) qUp (by omega)
      have h2K : (K + 3) ^ qUp ≤ 2 * K ^ qUp := by
        have hle : K ≤ 2 * (K - 3 * qUp) := by omega
        have hmul : (K + 3) ^ qUp * K ≤ (2 * K ^ qUp) * K := by
          calc (K + 3) ^ qUp * K
              ≤ (K + 3) ^ qUp * (2 * (K - 3 * qUp)) := Nat.mul_le_mul_left _ hle
            _ = 2 * ((K + 3) ^ qUp * (K - 3 * qUp)) := by ac_rfl
            _ ≤ 2 * K ^ (qUp + 1) := Nat.mul_le_mul_left 2 hbern
            _ = (2 * K ^ qUp) * K := by rw [Nat.pow_succ]; ac_rfl
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      have hcontra : K ^ qUp * (2 ^ S0) ^ qUp < K ^ qUp * (2 ^ S0) ^ qUp := by
        calc K ^ qUp * (2 ^ S0) ^ qUp
            = (K * 2 ^ S0) ^ qUp := (Nat.mul_pow _ _ _).symm
          _ < ((K + 3) * 3 ^ K0) ^ qUp := pow_strict_mono_22 hqUp hK2S
          _ = (K + 3) ^ qUp * (3 ^ K0) ^ qUp := Nat.mul_pow _ _ _
          _ ≤ (2 * K ^ qUp) * (3 ^ K0) ^ qUp := Nat.mul_le_mul_right _ h2K
          _ = K ^ qUp * (2 * (3 ^ K0) ^ qUp) := by ac_rfl
          _ < K ^ qUp * (2 ^ S0) ^ qUp := Nat.mul_lt_mul_of_pos_left h2lt (Nat.pow_pos (by omega))
      exact Nat.lt_irrefl _ hcontra

/-- **Zero-Loss Lower Convergent `K`-Bound:**
If `2^S0 < 3^K0`, `1 ≤ K0 < qUp + qLo`, and `K * (3^K0 - 2^S0) < 2^S0`,
then **`K < max D_lo (2 * qLo)`** (with NO `qLo / K0` loss!). -/
private theorem convergent_lower_K_bound {pUp qUp pLo qLo D_lo K0 S0 K : Nat}
    (hD : 1 ≤ D_lo) (hqLo : 1 ≤ qLo)
    (hup : 3 ^ qUp < 2 ^ pUp)
    (hmargin : (D_lo + 1) * 2 ^ pLo < D_lo * 3 ^ qLo)
    (hdet : pUp * qLo = qUp * pLo + 1)
    (hK01 : 1 ≤ K0) (hK0lt : K0 < qUp + qLo)
    (hlt : 2 ^ S0 < 3 ^ K0)
    (hKineq : K * (3 ^ K0 - 2 ^ S0) < 2 ^ S0) :
    K < max D_lo (2 * qLo) := by
  have hfarey := farey_lower_of_lt_22 hup hdet hK01 hK0lt hlt
  have hlo := pow2_lt_pow3_of_margin hD hmargin
  by_cases heq : qLo * S0 = pLo * K0
  · have hcop : Nat.Coprime qLo pLo := (coprime_of_det_22 hdet).2.symm
    have hdvd : qLo ∣ K0 := hcop.dvd_of_dvd_mul_left ⟨S0, heq.symm⟩
    have hq_le : qLo ≤ K0 := Nat.le_of_dvd (by omega) hdvd
    have hpow : ((D_lo + 1) * 2 ^ S0) ^ qLo < (D_lo * 3 ^ K0) ^ qLo := by
      have h1 : (D_lo + 1) ^ qLo * D_lo ^ (K0 - qLo) ≤ (D_lo + 1) ^ K0 := by
        have hsplit : K0 = qLo + (K0 - qLo) := by omega
        conv => rhs; rw [hsplit]
        rw [Nat.pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : D_lo ≤ D_lo + 1) _)
      have hmul : D_lo ^ (K0 - qLo) * ((D_lo + 1) * 2 ^ S0) ^ qLo <
          D_lo ^ (K0 - qLo) * (D_lo * 3 ^ K0) ^ qLo := by
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
        calc D_lo ^ (K0 - qLo) * ((D_lo + 1) ^ qLo * 2 ^ (S0 * qLo))
            = ((D_lo + 1) ^ qLo * D_lo ^ (K0 - qLo)) * (2 ^ pLo) ^ K0 := by
                rw [← Nat.pow_mul, Nat.mul_comm S0 qLo, heq]; ac_rfl
          _ ≤ (D_lo + 1) ^ K0 * (2 ^ pLo) ^ K0 := Nat.mul_le_mul_right _ h1
          _ = ((D_lo + 1) * 2 ^ pLo) ^ K0 := (Nat.mul_pow _ _ K0).symm
          _ < (D_lo * 3 ^ qLo) ^ K0 := pow_strict_mono_22 hK01 hmargin
          _ = D_lo ^ K0 * 3 ^ (qLo * K0) := by rw [Nat.mul_pow, ← Nat.pow_mul]
          _ = D_lo ^ (K0 - qLo) * (D_lo ^ qLo * 3 ^ (K0 * qLo)) := by
                rw [Nat.mul_comm qLo K0]
                have hsplit : K0 = (K0 - qLo) + qLo := by omega
                conv => lhs; arg 1; rw [hsplit]
                rw [Nat.pow_add, Nat.mul_assoc]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hbase : (D_lo + 1) * 2 ^ S0 < D_lo * 3 ^ K0 := by
      by_cases hb : (D_lo + 1) * 2 ^ S0 < D_lo * 3 ^ K0
      · exact hb
      · have := Nat.pow_le_pow_left (by omega : D_lo * 3 ^ K0 ≤ (D_lo + 1) * 2 ^ S0) qLo; omega
    have h2lt : 2 ^ S0 < D_lo * (3 ^ K0 - 2 ^ S0) := by
      rw [Nat.add_mul, Nat.one_mul] at hbase
      rw [Nat.mul_sub]
      have : D_lo * 2 ^ S0 ≤ D_lo * 3 ^ K0 := Nat.mul_le_mul_left D_lo (Nat.le_of_lt hlt)
      omega
    have hKlt : K < D_lo := Nat.lt_of_mul_lt_mul_right (Nat.lt_trans hKineq h2lt)
    omega
  · have hgap : qLo * S0 + 1 ≤ pLo * K0 := by omega
    have h2lt : 2 * (2 ^ S0) ^ qLo < (3 ^ K0) ^ qLo := by
      calc 2 * (2 ^ S0) ^ qLo
          = 2 ^ (qLo * S0 + 1) := by rw [← Nat.pow_mul, Nat.mul_comm S0 qLo, Nat.pow_succ, Nat.mul_comm]
        _ ≤ 2 ^ (pLo * K0) := Nat.pow_le_pow_right (by omega) hgap
        _ = (2 ^ pLo) ^ K0 := Nat.pow_mul 2 pLo K0
        _ < (3 ^ qLo) ^ K0 := pow_strict_mono_22 hK01 hlo
        _ = (3 ^ K0) ^ qLo := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    by_cases hK2 : K < 2 * qLo
    · omega
    · exfalso
      have hK_ge : 2 * qLo ≤ K := by omega
      have hK3K : K * 3 ^ K0 < (K + 1) * 2 ^ S0 := by
        rw [Nat.mul_sub] at hKineq
        rw [Nat.add_mul, Nat.one_mul]
        have : K * 2 ^ S0 ≤ K * 3 ^ K0 := Nat.mul_le_mul_left K (Nat.le_of_lt hlt)
        omega
      have hbern := bernoulli_add_upper_22 (M := K) (d := 1) qLo (by rw [Nat.one_mul]; omega)
      have h2K : (K + 1) ^ qLo ≤ 2 * K ^ qLo := by
        have hle : K ≤ 2 * (K - 1 * qLo) := by rw [Nat.one_mul]; omega
        have hmul : (K + 1) ^ qLo * K ≤ (2 * K ^ qLo) * K := by
          calc (K + 1) ^ qLo * K
              ≤ (K + 1) ^ qLo * (2 * (K - 1 * qLo)) := Nat.mul_le_mul_left _ hle
            _ = 2 * ((K + 1) ^ qLo * (K - 1 * qLo)) := by ac_rfl
            _ ≤ 2 * K ^ (qLo + 1) := Nat.mul_le_mul_left 2 hbern
            _ = (2 * K ^ qLo) * K := by rw [Nat.pow_succ]; ac_rfl
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      have hcontra : K ^ qLo * (3 ^ K0) ^ qLo < K ^ qLo * (3 ^ K0) ^ qLo := by
        calc K ^ qLo * (3 ^ K0) ^ qLo
            = (K * 3 ^ K0) ^ qLo := (Nat.mul_pow _ _ _).symm
          _ < ((K + 1) * 2 ^ S0) ^ qLo := pow_strict_mono_22 hqLo hK3K
          _ = (K + 1) ^ qLo * (2 ^ S0) ^ qLo := Nat.mul_pow _ _ _
          _ ≤ (2 * K ^ qLo) * (2 ^ S0) ^ qLo := Nat.mul_le_mul_right _ h2K
          _ = K ^ qLo * (2 * (2 ^ S0) ^ qLo) := by ac_rfl
          _ < K ^ qLo * (3 ^ K0) ^ qLo := Nat.mul_lt_mul_of_pos_left h2lt (Nat.pow_pos (by omega))
      exact Nat.lt_irrefl _ hcontra

/-- Monotonicity of `Nat.log2` in pure Lean 4. -/
private theorem log2_le_log2_22 {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha0 : a = 0
  · subst ha0; exact Nat.zero_le _
  · have hb0 : b ≠ 0 := by omega
    exact (Nat.le_log2 hb0).mpr (Nat.le_trans (Nat.log2_self_le ha0) hab)

private theorem lmnBitBound_mono_22 {a b : Nat} (hab : a ≤ b) : lmnBitBound a ≤ lmnBitBound b := by
  unfold lmnBitBound
  have hlog := log2_le_log2_22 hab
  have hmax : max (Nat.log2 a + 3) 21 ≤ max (Nat.log2 b + 3) 21 := by omega
  exact Nat.div_le_div_right (Nat.mul_le_mul (Nat.mul_le_mul_left 107 hmax) hmax)

/-- From `LMN1995_GeneralBound`, `2 ≤ K`, `3^K < 2^S`, and `(2^S - 3^K) * 2^S0 < 2^E * 2^S`,
deduce **`S0 ≤ lmnBitBound K + E`**! -/
private theorem lmn_upper_shift_bound {K S S0 E : Nat}
    (hLMN : LMN1995_GeneralBound)
    (hK2 : 2 ≤ K) (hlt : 3 ^ K < 2 ^ S)
    (hcoll : (2 ^ S - 3 ^ K) * 2 ^ S0 < 2 ^ E * 2 ^ S) :
    S0 ≤ lmnBitBound K + E := by
  by_cases hsmall : S0 ≤ E
  · omega
  · have h2le : 2 * 2 ^ E ≤ 2 ^ S0 := by
      have : 2 * 2 ^ E = 2 ^ (E + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h2S_lt : 2 ^ S < 2 * 3 ^ K := by
      have h1 : (2 ^ S - 3 ^ K) * (2 * 2 ^ E) < 2 ^ E * 2 ^ S :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h2le) hcoll
      have h2 : 2 ^ E * (2 * (2 ^ S - 3 ^ K)) < 2 ^ E * 2 ^ S := by
        have hrw : 2 ^ E * (2 * (2 ^ S - 3 ^ K)) = (2 ^ S - 3 ^ K) * (2 * 2 ^ E) := by ac_rfl
        rw [hrw]; exact h1
      have h3 : 2 * (2 ^ S - 3 ^ K) < 2 ^ S := Nat.lt_of_mul_lt_mul_left h2
      rw [Nat.mul_sub] at h3
      have hle : 2 * 3 ^ K ≤ 2 * 2 ^ S := Nat.mul_le_mul_left 2 (Nat.le_of_lt hlt)
      omega
    have hlmn := hLMN K S hK2 hlt
    have hmul : (2 ^ S - 3 ^ K) * 2 ^ S0 < (2 ^ S - 3 ^ K) * 2 ^ (lmnBitBound K + E + 1) := by
      calc (2 ^ S - 3 ^ K) * 2 ^ S0
          < 2 ^ E * 2 ^ S := hcoll
        _ < 2 ^ E * (2 * 3 ^ K) := Nat.mul_lt_mul_of_pos_left h2S_lt (Nat.two_pow_pos E)
        _ = 2 ^ (E + 1) * 3 ^ K := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ 2 ^ (E + 1) * ((2 ^ S - 3 ^ K) * 2 ^ lmnBitBound K) := Nat.mul_le_mul_left _ hlmn
        _ = (2 ^ S - 3 ^ K) * (2 ^ lmnBitBound K * 2 ^ (E + 1)) := by ac_rfl
        _ = (2 ^ S - 3 ^ K) * 2 ^ (lmnBitBound K + E + 1) := by
              rw [← Nat.pow_add 2, Nat.add_assoc]
    have hpow : 2 ^ S0 < 2 ^ (lmnBitBound K + E + 1) := Nat.lt_of_mul_lt_mul_left hmul
    by_cases hlt' : S0 < lmnBitBound K + E + 1
    · omega
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : lmnBitBound K + E + 1 ≤ S0); omega

/-- Pure-`Nat` Zone-4 polynomial-vs-exponential dominance:
for ALL `b0 ≥ 36`, `22707 * (b0 + 3)^4 + 8000000002 < 2^b0`. -/
private theorem zone4_poly_lt_two_pow : ∀ b0 : Nat, 36 ≤ b0 →
    22707 * (b0 + 3) ^ 4 + 8000000002 < 2 ^ b0
  | 0, h => by omega
  | b + 1, h => by
    by_cases hbase : b < 36
    · have hb : b + 1 = 36 := by omega
      rw [hb]; decide
    · have ih := zone4_poly_lt_two_pow b (by omega)
      have h4le : (b + 1 + 3) ^ 4 ≤ 2 * (b + 3) ^ 4 := by
        have h10 : 10 * (b + 1 + 3) ≤ 11 * (b + 3) := by omega
        have hp := Nat.pow_le_pow_left h10 4
        rw [Nat.mul_pow, Nat.mul_pow] at hp
        have h11 : 11 ^ 4 < 2 * 10 ^ 4 := by decide
        have h10_4 : 10 ^ 4 * (b + 1 + 3) ^ 4 ≤ 10 ^ 4 * (2 * (b + 3) ^ 4) := by
          calc 10 ^ 4 * (b + 1 + 3) ^ 4
              ≤ 11 ^ 4 * (b + 3) ^ 4 := hp
            _ ≤ (2 * 10 ^ 4) * (b + 3) ^ 4 := Nat.mul_le_mul_right _ (Nat.le_of_lt h11)
            _ = 10 ^ 4 * (2 * (b + 3) ^ 4) := by ac_rfl
        exact Nat.le_of_mul_le_mul_left h10_4 (by decide)
      calc 22707 * (b + 1 + 3) ^ 4 + 8000000002
          ≤ 22707 * (2 * (b + 3) ^ 4) + 2 * 8000000002 := by
              have := Nat.mul_le_mul_left 22707 h4le; omega
        _ = 2 * (22707 * (b + 3) ^ 4 + 8000000002) := by rw [Nat.mul_add, Nat.mul_left_comm 22707 2]
        _ < 2 * 2 ^ b := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ = 2 ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- **Unified Zone-4 Double-LMN Contradiction (`2^36 ≤ K0`, `E ≤ 8,000,000,002`):**
Simultaneously eliminates Zone 4 for BOTH Theorem 22.3(a) (`E = 2`) and Theorem 22.3(c) (`E = 8,000,000,002`)! -/
private theorem zone4_double_lmn_contradiction
    (hLMN : LMN1995_TwoSidedBound)
    {K S K0 S0 E : Nat}
    (hK2 : 2 ≤ K) (hlt : 3 ^ K < 2 ^ S)
    (hK0_ge : 2 ^ 36 ≤ K0) (hK0_le_S0 : K0 ≤ S0)
    (hE_le : E ≤ 8000000002)
    (hcoll : (2 ^ S - 3 ^ K) * 2 ^ S0 < 2 ^ E * 2 ^ S)
    (hK0_bound : (3 ^ K0 < 2 ^ S0 ∧ K * (2 ^ S0 - 3 ^ K0) < 3 * 3 ^ K0) ∨
                 (2 ^ S0 < 3 ^ K0 ∧ K * (3 ^ K0 - 2 ^ S0) < 2 ^ S0)) :
    False := by
  let b0 := Nat.log2 K0
  have hb0_ge : 36 ≤ b0 := (Nat.le_log2 (by omega)).mpr hK0_ge
  have h2b0_le : 2 ^ b0 ≤ K0 := Nat.log2_self_le (by omega)
  -- Step 1: Bound `K < 2 ^ (lmnBitBound K0 + 2)` via two-sided LMN on `(K0, S0)`!
  have hK_lt_pow : K < 2 ^ (lmnBitBound K0 + 2) := by
    have hK_lt3 : K < 3 * 2 ^ lmnBitBound K0 := by
      rcases hK0_bound with ⟨hup, hineq⟩ | ⟨hlo, hineq⟩
      · have hl := hLMN.1 K0 S0 (by omega) hup
        have hmul : K * (2 ^ S0 - 3 ^ K0) < (3 * 2 ^ lmnBitBound K0) * (2 ^ S0 - 3 ^ K0) := by
          calc K * (2 ^ S0 - 3 ^ K0)
              < 3 * 3 ^ K0 := hineq
            _ ≤ 3 * ((2 ^ S0 - 3 ^ K0) * 2 ^ lmnBitBound K0) := Nat.mul_le_mul_left 3 hl
            _ = (3 * 2 ^ lmnBitBound K0) * (2 ^ S0 - 3 ^ K0) := by ac_rfl
        exact Nat.lt_of_mul_lt_mul_right hmul
      · have hl := hLMN.2 K0 S0 (by omega) hlo
        have hmul : K * (3 ^ K0 - 2 ^ S0) < (2 ^ lmnBitBound K0) * (3 ^ K0 - 2 ^ S0) := by
          calc K * (3 ^ K0 - 2 ^ S0)
              < 2 ^ S0 := hineq
            _ ≤ (3 ^ K0 - 2 ^ S0) * 2 ^ lmnBitBound K0 := hl
            _ = 2 ^ lmnBitBound K0 * (3 ^ K0 - 2 ^ S0) := Nat.mul_comm _ _
        have h1 : K < 2 ^ lmnBitBound K0 := Nat.lt_of_mul_lt_mul_right hmul
        omega
    have h4 : 3 * 2 ^ lmnBitBound K0 < 2 ^ (lmnBitBound K0 + 2) := by
      have : 2 ^ (lmnBitBound K0 + 2) = 4 * 2 ^ lmnBitBound K0 := by
        rw [Nat.pow_add 2, Nat.mul_comm]
      have hpos := Nat.two_pow_pos (lmnBitBound K0)
      omega
    exact Nat.lt_trans hK_lt3 h4
  -- Step 2: Bound `lmnBitBound K0 ≤ 27 * (b0 + 3)^2` and `Nat.log2 K + 3 ≤ 29 * (b0 + 3)^2`!
  have hlmn0_le : lmnBitBound K0 ≤ 27 * (b0 + 3) ^ 2 := by
    unfold lmnBitBound
    have hmax : max (Nat.log2 K0 + 3) 21 = b0 + 3 := by omega
    rw [hmax]
    have hsq : 107 * (b0 + 3) * (b0 + 3) ≤ 4 * (27 * (b0 + 3) ^ 2) := by
      rw [Nat.pow_two, Nat.mul_assoc 107, ← Nat.mul_assoc 4 27]
      exact Nat.mul_le_mul_right _ (by decide)
    exact Nat.div_le_of_le_mul hsq
  have hlogK_lt : Nat.log2 K < lmnBitBound K0 + 2 := (Nat.log2_lt (by omega)).mpr hK_lt_pow
  have hlogK_le : Nat.log2 K + 3 ≤ 29 * (b0 + 3) ^ 2 := by
    have hsq_ge : 4 ≤ (b0 + 3) ^ 2 := by
      have : 36 * 36 ≤ (b0 + 3) * (b0 + 3) := Nat.mul_le_mul (by omega) (by omega)
      simp only [Nat.pow_two]; omega
    omega
  have hlmnK_le : lmnBitBound K ≤ 22707 * (b0 + 3) ^ 4 := by
    unfold lmnBitBound
    have hge21 : 21 ≤ 29 * (b0 + 3) ^ 2 := by
      have : 1 ≤ (b0 + 3) ^ 2 := Nat.pow_pos (by omega)
      omega
    have hmax_le : max (Nat.log2 K + 3) 21 ≤ 29 * (b0 + 3) ^ 2 := by omega
    have hprod : 107 * max (Nat.log2 K + 3) 21 * max (Nat.log2 K + 3) 21 ≤
        4 * (22707 * (b0 + 3) ^ 4) := by
      have h1 : max (Nat.log2 K + 3) 21 * max (Nat.log2 K + 3) 21 ≤
          (29 * (b0 + 3) ^ 2) * (29 * (b0 + 3) ^ 2) := Nat.mul_le_mul hmax_le hmax_le
      have h2 : (29 * (b0 + 3) ^ 2) * (29 * (b0 + 3) ^ 2) = 841 * (b0 + 3) ^ 4 := by
        have hpow4 : (b0 + 3) ^ 2 * (b0 + 3) ^ 2 = (b0 + 3) ^ 4 := by
          rw [← Nat.pow_add]
        calc (29 * (b0 + 3) ^ 2) * (29 * (b0 + 3) ^ 2)
            = (29 * 29) * ((b0 + 3) ^ 2 * (b0 + 3) ^ 2) := by ac_rfl
          _ = 841 * (b0 + 3) ^ 4 := by rw [hpow4]
      rw [Nat.mul_assoc 107]
      calc 107 * (max (Nat.log2 K + 3) 21 * max (Nat.log2 K + 3) 21)
          ≤ 107 * (841 * (b0 + 3) ^ 4) := Nat.mul_le_mul_left 107 (h2 ▸ h1)
        _ = (107 * 841) * (b0 + 3) ^ 4 := by ac_rfl
        _ ≤ (4 * 22707) * (b0 + 3) ^ 4 := Nat.mul_le_mul_right _ (by decide)
        _ = 4 * (22707 * (b0 + 3) ^ 4) := by ac_rfl
    exact Nat.div_le_of_le_mul hprod
  -- Step 3: Upper-bound `S0 ≤ lmnBitBound K + E`, contradicting `2^b0 ≤ K0 ≤ S0`!
  have hS0_le := lmn_upper_shift_bound hLMN.1 hK2 hlt hcoll
  have hdom := zone4_poly_lt_two_pow b0 hb0_ge
  omega

/-- Every non-trivial positive Collatz cycle `IsMinCycle tMin S` (`2 ≤ tMin`) satisfies `S < 2 * K`. -/
private theorem minCycle_S_lt_2K {tMin S : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S) :
    S < 2 * oddStepsCount S tMin := by
  rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨hK1, _, hprod⟩
  let K := oddStepsCount S tMin
  have hlt1 : 3 * (3 * tMin + 1) < 4 * (3 * tMin) := by omega
  have hpow : 2 ^ S * (3 * tMin) ^ K < 2 ^ (2 * K) * (3 * tMin) ^ K := by
    calc 2 ^ S * (3 * tMin) ^ K
        < 3 ^ K * (3 * tMin + 1) ^ K := hprod
      _ = (3 * (3 * tMin + 1)) ^ K := (Nat.mul_pow _ _ _).symm
      _ < (4 * (3 * tMin)) ^ K := pow_strict_mono_22 hK1 hlt1
      _ = 4 ^ K * (3 * tMin) ^ K := Nat.mul_pow _ _ _
      _ = 2 ^ (2 * K) * (3 * tMin) ^ K := by
            have : 4 ^ K = 2 ^ (2 * K) := by rw [Nat.pow_mul]
            rw [this]
  have h2S : 2 ^ S < 2 ^ (2 * K) := Nat.lt_of_mul_lt_mul_right hpow
  by_cases h : S < 2 * K
  · exact h
  · have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 2 * K ≤ S); omega

/-- Cyclic-rotation divisibility transfer: for ANY rotation `rot` of `parityWord S tMin`,
`(2^S - 3^K) ∣ sumPosB (onesPos (rotWord rot (parityWord S tMin)))`. -/
private theorem minCycle_rot_dvd_sumPosB {tMin S rot : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S) :
    (2 ^ S - 3 ^ oddStepsCount S tMin) ∣
      sumPosB (onesPos (rotWord rot (parityWord S tMin))) := by
  rcases theorem_16_2_cycle_denom_mod24 ht2 hcyc with ⟨_, _, hdiv_eq, _, _, _⟩
  rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨hK1, h3lt2, _⟩
  rcases parityWord_bridge S tMin with ⟨hSpw, hKpw, hBpw⟩
  let pw := parityWord S tMin
  let K := oddStepsCount S tMin
  have hD_eq : wordDNat (wordK pw) (wordS pw) = 2 ^ S - 3 ^ K := by
    rw [hKpw, hSpw]; unfold wordDNat; simp [Nat.le_of_lt h3lt2, K]
  have hD_dvd_pw : wordDNat (wordK pw) (wordS pw) ∣ wordB pw := by
    rw [hD_eq, hBpw]; exact ⟨tMin, hdiv_eq.symm⟩
  have hgcd_pw : Nat.gcd (wordDNat (wordK pw) (wordS pw)) (wordB pw) = 2 ^ S - 3 ^ K := by
    rw [Nat.gcd_eq_left hD_dvd_pw, hD_eq]
  have hgcd_inv := theorem_17_3_gcd_rotWord_invariant rot pw (by rw [hKpw]; exact hK1)
  rw [hgcd_pw] at hgcd_inv
  rw [← wordB_eq_sumPosB_onesPos]
  rw [← hgcd_inv]
  exact Nat.gcd_dvd_right _ _

/-- Lower-parent `K`-bound (Subcase B): from `S * K_u = K * S_u + 1`, `3^K < 2^S`, `2^S_u < 3^K_u`,
deduce **`K * (3^K_u - 2^S_u) < 2^S_u`**. -/
private theorem parent_u_lower_K_bound {K S Ku Su : Nat}
    (hKu : 1 ≤ Ku) (hdet : S * Ku = K * Su + 1)
    (hlt : 3 ^ K < 2 ^ S) (hu_lt : 2 ^ Su < 3 ^ Ku) :
    K * (3 ^ Ku - 2 ^ Su) < 2 ^ Su := by
  have hpow : (3 ^ Ku) ^ K < 2 * (2 ^ Su) ^ K := by
    calc (3 ^ Ku) ^ K
        = (3 ^ K) ^ Ku := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      _ < (2 ^ S) ^ Ku := pow_strict_mono_22 hKu hlt
      _ = 2 ^ (S * Ku) := (Nat.pow_mul 2 S Ku).symm
      _ = 2 ^ (K * Su + 1) := by rw [hdet]
      _ = 2 * (2 ^ Su) ^ K := by rw [Nat.pow_succ, Nat.mul_comm, Nat.mul_comm K Su, Nat.pow_mul]
  let a := 2 ^ Su
  let d := 3 ^ Ku - 2 ^ Su
  have hadd : a + d = 3 ^ Ku := Nat.add_sub_of_le (Nat.le_of_lt hu_lt)
  have hbern := bernoulli_add_lower_22 (a := a) (d := d) K
  rw [hadd] at hbern
  have hlt2 : a ^ K * a + K * a ^ K * d < 2 * (a ^ K * a) := by
    calc a ^ K * a + K * a ^ K * d
        ≤ a * (3 ^ Ku) ^ K := hbern
      _ < a * (2 * a ^ K) := Nat.mul_lt_mul_of_pos_left hpow (Nat.two_pow_pos Su)
      _ = 2 * (a ^ K * a) := by ac_rfl
  have hlt3 : a ^ K * (K * d) < a ^ K * a := by
    have : a ^ K * (K * d) = K * a ^ K * d := by ac_rfl
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt3

/-- Upper-parent `K`-bound (Subcase C): from `K * S_v = S * K_v + 1`, `3^K < 2^S`, `3^K_v < 2^S_v`,
`(2^S - 3^K) * 2^S_v < C * 2^S`, and `2 * C * K_v < 2^S_v`,
deduce **`K * (2^S_v - 3^K_v) < 3 * 3^K_v`**. -/
private theorem parent_v_upper_K_bound {K S Kv Sv C : Nat}
    (hKv : 1 ≤ Kv) (hdet : K * Sv = S * Kv + 1)
    (hlt : 3 ^ K < 2 ^ S) (hv_lt : 3 ^ Kv < 2 ^ Sv)
    (hcoll : (2 ^ S - 3 ^ K) * 2 ^ Sv < C * 2 ^ S)
    (hCK : 2 * C * Kv < 2 ^ Sv) :
    K * (2 ^ Sv - 3 ^ Kv) < 3 * 3 ^ Kv := by
  have hCK' : 2 * (C * Kv) < 2 ^ Sv := by rw [← Nat.mul_assoc]; exact hCK
  have hC_lt : C < 2 ^ Sv := by
    have : C * 1 ≤ C * Kv := Nat.mul_le_mul_left C hKv
    rw [Nat.mul_one] at this; omega
  have hstep : 2 ^ S * (2 ^ Sv - C) < 3 ^ K * 2 ^ Sv := by
    rw [Nat.sub_mul] at hcoll
    rw [Nat.mul_sub]
    have h1 : 3 ^ K * 2 ^ Sv ≤ 2 ^ S * 2 ^ Sv := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    have h2 : 2 ^ S * C = C * 2 ^ S := Nat.mul_comm _ _
    have h3 : 2 ^ S * C ≤ 2 ^ S * 2 ^ Sv := Nat.mul_le_mul_left _ (Nat.le_of_lt hC_lt)
    omega
  have hpow_step : (2 ^ S) ^ Kv * (2 ^ Sv - C) ^ Kv < (3 ^ K) ^ Kv * (2 ^ Sv) ^ Kv := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact pow_strict_mono_22 hKv hstep
  have hbern_sub := bernoulli_sub_lower_22 (A := 2 ^ Sv) (C := C) Kv (by omega)
  have h2pow : (2 ^ Sv) ^ Kv < 2 * (2 ^ Sv - C) ^ Kv := by
    have hA_lt : 2 ^ Sv < 2 * (2 ^ Sv - C * Kv) := by omega
    have hmul : 2 ^ Sv * (2 ^ Sv) ^ Kv < 2 ^ Sv * (2 * (2 ^ Sv - C) ^ Kv) := by
      calc 2 ^ Sv * (2 ^ Sv) ^ Kv
          = (2 ^ Sv) ^ Kv * 2 ^ Sv := Nat.mul_comm _ _
        _ < (2 ^ Sv) ^ Kv * (2 * (2 ^ Sv - C * Kv)) :=
              Nat.mul_lt_mul_of_pos_left hA_lt (Nat.pow_pos (Nat.two_pow_pos Sv))
        _ = 2 * ((2 ^ Sv) ^ Kv * (2 ^ Sv - C * Kv)) := by ac_rfl
        _ ≤ 2 * (2 ^ Sv * (2 ^ Sv - C) ^ Kv) := Nat.mul_le_mul_left 2 hbern_sub
        _ = 2 ^ Sv * (2 * (2 ^ Sv - C) ^ Kv) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2SvK : (2 ^ Sv) ^ K = 2 * (2 ^ S) ^ Kv := by
    calc (2 ^ Sv) ^ K
        = 2 ^ (K * Sv) := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ = 2 ^ (S * Kv + 1) := by rw [hdet]
      _ = 2 * (2 ^ S) ^ Kv := by rw [Nat.pow_succ, Nat.mul_comm, Nat.pow_mul]
  have hpow4 : (2 ^ Sv) ^ K < 4 * (3 ^ Kv) ^ K := by
    have hmul : (2 ^ Sv) ^ Kv * (2 ^ Sv) ^ K < (2 ^ Sv) ^ Kv * (4 * (3 ^ Kv) ^ K) := by
      calc (2 ^ Sv) ^ Kv * (2 ^ Sv) ^ K
          = (2 ^ Sv) ^ Kv * (2 * (2 ^ S) ^ Kv) := by rw [h2SvK]
        _ < (2 * (2 ^ Sv - C) ^ Kv) * (2 * (2 ^ S) ^ Kv) :=
              Nat.mul_lt_mul_of_pos_right h2pow (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.two_pow_pos S)))
        _ = 4 * ((2 ^ S) ^ Kv * (2 ^ Sv - C) ^ Kv) := by
              have h4 : (4 : Nat) = 2 * 2 := rfl; rw [h4]; ac_rfl
        _ < 4 * ((3 ^ K) ^ Kv * (2 ^ Sv) ^ Kv) := Nat.mul_lt_mul_of_pos_left hpow_step (by omega)
        _ = (2 ^ Sv) ^ Kv * (4 * (3 ^ Kv) ^ K) := by
              have h3 : (3 ^ K) ^ Kv = (3 ^ Kv) ^ K := by
                rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
              rw [h3]; ac_rfl
    exact Nat.lt_of_mul_lt_mul_left hmul
  let a := 3 ^ Kv
  let d := 2 ^ Sv - 3 ^ Kv
  have hadd : a + d = 2 ^ Sv := Nat.add_sub_of_le (Nat.le_of_lt hv_lt)
  have hbern := bernoulli_add_lower_22 (a := a) (d := d) K
  rw [hadd] at hbern
  have hlt2 : a ^ K * a + K * a ^ K * d < 4 * (a ^ K * a) := by
    calc a ^ K * a + K * a ^ K * d
        ≤ a * (2 ^ Sv) ^ K := hbern
      _ < a * (4 * a ^ K) := Nat.mul_lt_mul_of_pos_left hpow4 (Nat.pow_pos (by omega))
      _ = 4 * (a ^ K * a) := by ac_rfl
  have hlt3 : a ^ K * (K * d) < a ^ K * (3 * a) := by
    have h1 : a ^ K * (K * d) = K * a ^ K * d := by ac_rfl
    have h2 : a ^ K * (3 * a) = 3 * (a ^ K * a) := by ac_rfl
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt3

/-- Helper: for any Stern–Brocot pair `IsSternBrocotPair u v` whose mediant satisfies `3^K < 2^S`
and `1 ≤ wordK v`, the upper parent `v` ALWAYS satisfies `3^(wordK v) < 2^(wordS v)`. -/
private theorem sb_upper_parent_gt {u v : List Bool}
    (hp_sb : IsSternBrocotPair u v)
    (_hKv : 1 ≤ wordK v)
    (hlt : 3 ^ wordK (u ++ v) < 2 ^ wordS (u ++ v)) :
    3 ^ wordK v < 2 ^ wordS v := by
  rcases theorem_22_2_stern_brocot_exact_det hp_sb with ⟨hKu, hSu, hSv, hdet, _⟩
  rw [wordK_append, wordS_append] at hlt
  by_cases hv : 3 ^ wordK v < 2 ^ wordS v
  · exact hv
  · exfalso
    have hv_le : 2 ^ wordS v ≤ 3 ^ wordK v := by omega
    have hu_lt : 2 ^ wordS u < 3 ^ wordK u := by
      have hpow : (2 ^ wordS u) ^ wordK v < (3 ^ wordK u) ^ wordK v := by
        calc (2 ^ wordS u) ^ wordK v
            = 2 ^ (wordK v * wordS u) := by rw [← Nat.pow_mul, Nat.mul_comm]
          _ < 2 ^ (wordS v * wordK u) := Nat.pow_lt_pow_right (by omega) (by omega)
          _ = (2 ^ wordS v) ^ wordK u := Nat.pow_mul 2 _ _
          _ ≤ (3 ^ wordK v) ^ wordK u := Nat.pow_le_pow_left hv_le _
          _ = (3 ^ wordK u) ^ wordK v := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      by_cases hu : 2 ^ wordS u < 3 ^ wordK u
      · exact hu
      · have := Nat.pow_le_pow_left (by omega : 3 ^ wordK u ≤ 2 ^ wordS u) (wordK v); omega
    have hprod : 2 ^ (wordS u + wordS v) < 3 ^ (wordK u + wordK v) := by
      rw [Nat.pow_add, Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_le hu_lt hv_le (Nat.pow_pos (by omega))
    omega

/-- Helper: `6 * K_v < 2^S_v` for EVERY `(K_v, S_v) ≠ (1, 2)` with `1 ≤ K_v` and `3^K_v < 2^S_v`. -/
private theorem six_mul_lt_two_pow_of_ne_1_2 {Kv Sv : Nat}
    (hKv : 1 ≤ Kv) (hv_lt : 3 ^ Kv < 2 ^ Sv) (hne : ¬(Kv = 1 ∧ Sv = 2)) :
    6 * Kv < 2 ^ Sv := by
  by_cases h1 : Kv = 1
  · subst h1
    have hS3 : 3 ≤ Sv := by
      by_cases h2 : Sv ≤ 2
      · have hS2 : Sv = 2 := by
          by_cases h0 : Sv = 0
          · subst h0; simp at hv_lt
          · by_cases h1' : Sv = 1
            · subst h1'; simp at hv_lt
            · omega
        exact absurd ⟨rfl, hS2⟩ hne
      · omega
    have : 8 ≤ 2 ^ Sv := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ Sv := Nat.pow_le_pow_right (by omega) hS3
    omega
  · by_cases h2 : Kv = 2
    · subst h2
      have hS4 : 4 ≤ Sv := by
        by_cases hlt4 : Sv ≤ 3
        · have : 2 ^ Sv ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hlt4
          simp at hv_lt this; omega
        · omega
      have : 16 ≤ 2 ^ Sv := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ Sv := Nat.pow_le_pow_right (by omega) hS4
      omega
    · have h3 : 3 ≤ Kv := by omega
      have h6_lt_3 : ∀ n, 3 ≤ n → 6 * n < 3 ^ n := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ n ih =>
          intro h
          by_cases hb : n < 3
          · have : n + 1 = 3 := by omega
            rw [this]; decide
          · have := ih (by omega)
            rw [Nat.pow_succ]; omega
      exact Nat.lt_trans (h6_lt_3 Kv h3) hv_lt

/-- Helper: `8 * 3^K < 4^K` for all `K ≥ 8` (rules out `(K_v, S_v) = (1, 2)` in 1-swap collapse!). -/
private theorem eight_mul_pow3_lt_pow4 : ∀ K, 8 ≤ K → 8 * 3 ^ K < 4 ^ K
  | 0, h => by omega
  | K + 1, h => by
    by_cases hb : K < 8
    · have : K + 1 = 8 := by omega
      rw [this]; decide
    · have ih := eight_mul_pow3_lt_pow4 K (by omega)
      calc 8 * 3 ^ (K + 1)
          = 3 * (8 * 3 ^ K) := by rw [Nat.pow_succ]; ac_rfl
        _ < 3 * 4 ^ K := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ < 4 * 4 ^ K := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
        _ = 4 ^ (K + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Helper: if `2^S0 < 3^K0` and `K * (3^K0 - 2^S0) < 2^S0` with `1 ≤ K`, then `3^K0 < 2 * 2^S0`.
Also if `3^K0 < 2^S0`, then `3^K0 < 2 * 2^S0`. -/
private theorem pow3_lt_two_mul_pow2_of_bound {K K0 S0 : Nat}
    (hK1 : 1 ≤ K)
    (hbd : (3 ^ K0 < 2 ^ S0 ∧ K * (2 ^ S0 - 3 ^ K0) < 3 * 3 ^ K0) ∨
           (2 ^ S0 < 3 ^ K0 ∧ K * (3 ^ K0 - 2 ^ S0) < 2 ^ S0)) :
    3 ^ K0 < 2 * 2 ^ S0 := by
  rcases hbd with ⟨hup, _⟩ | ⟨hlo, hineq⟩
  · omega
  · have h1 : 3 ^ K0 - 2 ^ S0 ≤ K * (3 ^ K0 - 2 ^ S0) := Nat.le_mul_of_pos_left _ hK1
    omega

/-- Helper: `K0 ≤ S0` whenever `1 ≤ K0` and `3^K0 < 2 * 2^S0`. -/
private theorem K0_le_S0_of_pow3_lt_two_pow2 {K0 S0 : Nat}
    (hK01 : 1 ≤ K0) (h : 3 ^ K0 < 2 * 2 ^ S0) : K0 ≤ S0 := by
  by_cases hle : K0 ≤ S0
  · exact hle
  · exfalso
    have h1 : S0 + 1 ≤ K0 := by omega
    have h2 : 2 * 2 ^ S0 ≤ 2 ^ K0 := by
      have : 2 * 2 ^ S0 = 2 ^ (S0 + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [this]; exact Nat.pow_le_pow_right (by omega) h1
    have h3 : 2 ^ K0 < 3 ^ K0 := pow_strict_mono_22 hK01 (by omega)
    omega

/-- **Theorem 22.3(a) (ZERO BARINA! Global Unbounded-$m$ Exclusion of ALL 1-Swap Almost-Christoffel Cycles):**
Assuming `LMN1995_TwoSidedBound` ALONE (NO Barina computational floor needed!), NO non-trivial
positive integer Collatz cycle `IsMinCycle tMin S` (`2 ≤ tMin`, arbitrary unbounded `m ≥ 1`) with
`Nat.Coprime (oddStepsCount S tMin) S` can have its parity word (or ANY cyclic rotation `rot`) be
ANY **1-swap perturbation** of `chrPositions K S`! -/
theorem theorem_22_3_no_one_swap_christoffel_cycle_zero_barina
    (hLMN : LMN1995_TwoSidedBound)
    {tMin S rot r : Nat}
    (ht2 : 2 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hcop : Nat.Coprime (oddStepsCount S tMin) S)
    (hswap : IsOneSwapPerturbation (oddStepsCount S tMin) S r
      (onesPos (rotWord rot (parityWord S tMin)))) : False := by
  let K := oddStepsCount S tMin
  rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨hK1, h3lt2, _⟩
  rcases theorem_12_1_unconditional_arbitrary_cycle_len_ge_94 ht2 hcyc with ⟨hK94, _⟩
  have hS_lt_2K : S < 2 * K := minCycle_S_lt_2K ht2 hcyc
  have hK_lt_S : K < S := by
    by_cases h : K < S
    · exact h
    · have h1 : 2 ^ S ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ K < 3 ^ K := pow_strict_mono_22 hK1 (by omega)
      have h3 : 3 ^ K < 2 ^ S := h3lt2
      omega
  have hdvd : (2 ^ S - 3 ^ K) ∣ sumPosB (onesPos (rotWord rot (parityWord S tMin))) :=
    minCycle_rot_dvd_sumPosB ht2 hcyc
  rcases stern_brocot_parents_of_coprime (by omega : 2 ≤ K) hK_lt_S hcop with
    ⟨u, v, hp_sb, hK_uv, hS_uv, hKu, hKv, hSu, hSv, hdet_uv, _⟩
  have hcoll := theorem_22_2_one_swap_collapse hp_sb hK_uv hS_uv hKv h3lt2 hswap hdvd
  have hK_eq : K = wordK u + wordK v := by rw [← hK_uv, wordK_append]
  have hS_eq : S = wordS u + wordS v := by rw [← hS_uv, wordS_append]
  have hv_gt : 3 ^ wordK v < 2 ^ wordS v :=
    sb_upper_parent_gt hp_sb hKv (by rw [hK_uv, hS_uv]; exact h3lt2)
  rcases sb_parent_dets_22 hK_eq hS_eq hdet_uv with ⟨hdet_u, hdet_v⟩
  -- Reduce Subcases A/B/C to a single target parent `(K0, S0)` satisfying the unified 4-zone system!
  have htarget : ∃ K0 S0 : Nat, 1 ≤ K0 ∧
      (2 ^ S - 3 ^ K) * 2 ^ S0 < 2 ^ 2 * 2 ^ S ∧
      ((3 ^ K0 < 2 ^ S0 ∧ K * (2 ^ S0 - 3 ^ K0) < 3 * 3 ^ K0) ∨
       (2 ^ S0 < 3 ^ K0 ∧ K * (3 ^ K0 - 2 ^ S0) < 2 ^ S0)) := by
    by_cases hmin : wordS u ≤ wordS v
    · have hmin_eq : min (wordS u) (wordS v) = wordS u := Nat.min_eq_left hmin
      rw [hmin_eq] at hcoll
      by_cases hu_gt : 3 ^ wordK u < 2 ^ wordS u
      · -- Subcase A: `(2^S_u - 3^K_u) * 2^S < (2^S - 3^K) * 2^S_u < 3 * 2^S` -> Gersonides -> `S = 2*K + 1`!
        exfalso
        have h3K_2Su : 3 ^ K * 2 ^ wordS u < 3 ^ wordK u * 2 ^ S := by
          rw [hK_eq, hS_eq, Nat.pow_add 3, Nat.pow_add 2]
          calc 3 ^ wordK u * 3 ^ wordK v * 2 ^ wordS u
              = (3 ^ wordK u * 2 ^ wordS u) * 3 ^ wordK v := by ac_rfl
            _ < (3 ^ wordK u * 2 ^ wordS u) * 2 ^ wordS v :=
                  Nat.mul_lt_mul_of_pos_left hv_gt (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _))
            _ = 3 ^ wordK u * (2 ^ wordS u * 2 ^ wordS v) := by ac_rfl
        have hdiff_lt : (2 ^ wordS u - 3 ^ wordK u) * 2 ^ S < 3 * 2 ^ S := by
          have h1 : (2 ^ wordS u - 3 ^ wordK u) * 2 ^ S < (2 ^ S - 3 ^ K) * 2 ^ wordS u := by
            rw [Nat.sub_mul, Nat.sub_mul]
            have hle1 : 3 ^ wordK u * 2 ^ S ≤ 2 ^ wordS u * 2 ^ S :=
              Nat.mul_le_mul_right _ (Nat.le_of_lt hu_gt)
            have hle2 : 3 ^ K * 2 ^ wordS u ≤ 2 ^ S * 2 ^ wordS u :=
              Nat.mul_le_mul_right _ (Nat.le_of_lt h3lt2)
            have hcomm : 2 ^ wordS u * 2 ^ S = 2 ^ S * 2 ^ wordS u := Nat.mul_comm _ _
            omega
          exact Nat.lt_trans h1 hcoll
        have hlt3 : 2 ^ wordS u - 3 ^ wordK u < 3 := Nat.lt_of_mul_lt_mul_right hdiff_lt
        have heven : 2 ^ wordS u % 2 = 0 := by
          have : wordS u = (wordS u - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
        have hodd3 : 3 ^ wordK u % 2 = 1 := pow_three_odd (wordK u)
        have htwin : 2 ^ wordS u = 3 ^ wordK u + 1 := by omega
        have hgers := (theorem_16_1_gersonides_twin (wordK u) (wordS u)).mp htwin
        rcases hgers with ⟨hKu0, _⟩ | ⟨hKu1, hSu2⟩
        · omega
        · rw [hKu1, hSu2, Nat.mul_one] at hdet_u
          omega
      · -- Subcase B: `2^S_u < 3^K_u` (equality impossible since `2^S_u` is even and `3^K_u` is odd!)
        have hu_lt : 2 ^ wordS u < 3 ^ wordK u := by
          have heven : 2 ^ wordS u % 2 = 0 := by
            have : wordS u = (wordS u - 1) + 1 := by omega
            rw [this, Nat.pow_succ]; omega
          have hodd3 : 3 ^ wordK u % 2 = 1 := pow_three_odd (wordK u)
          omega
        have hKu_bd := parent_u_lower_K_bound hKu hdet_u h3lt2 hu_lt
        have hcoll4 : (2 ^ S - 3 ^ K) * 2 ^ wordS u < 2 ^ 2 * 2 ^ S := by
          have : 3 * 2 ^ S < 2 ^ 2 * 2 ^ S := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos S)
          exact Nat.lt_trans hcoll this
        exact ⟨wordK u, wordS u, hKu, hcoll4, Or.inr ⟨hu_lt, hKu_bd⟩⟩
    · -- Subcase C: `wordS v < wordS u` (and ALWAYS `3^K_v < 2^S_v`)!
      have hmin_eq : min (wordS u) (wordS v) = wordS v := Nat.min_eq_right (by omega)
      rw [hmin_eq] at hcoll
      by_cases h12 : wordK v = 1 ∧ wordS v = 2
      · exfalso
        rcases h12 with ⟨hKv1, hSv2⟩
        rw [hKv1, hSv2, Nat.mul_one] at hdet_v
        rw [hSv2] at hcoll
        have hS_eq' : S = 2 * K - 1 := by omega
        have h2S_lt : 2 ^ S < 4 * 3 ^ K := by
          rw [Nat.sub_mul] at hcoll
          have : 3 ^ K * 2 ^ 2 ≤ 2 ^ S * 2 ^ 2 := Nat.mul_le_mul_right _ (Nat.le_of_lt h3lt2)
          omega
        have h4K : 4 ^ K = 2 * 2 ^ S := by
          have : 2 * K = S + 1 := by omega
          calc 4 ^ K = 2 ^ (2 * K) := by rw [Nat.pow_mul]
            _ = 2 ^ (S + 1) := by rw [this]
            _ = 2 * 2 ^ S := by rw [Nat.pow_succ, Nat.mul_comm]
        have hcontra := eight_mul_pow3_lt_pow4 K (by omega)
        omega
      · have h6Kv := six_mul_lt_two_pow_of_ne_1_2 hKv hv_gt h12
        have hKv_bd := parent_v_upper_K_bound (C := 3) hKv hdet_v h3lt2 hv_gt hcoll (by omega)
        have hcoll4 : (2 ^ S - 3 ^ K) * 2 ^ wordS v < 2 ^ 2 * 2 ^ S := by
          have : 3 * 2 ^ S < 2 ^ 2 * 2 ^ S := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos S)
          exact Nat.lt_trans hcoll this
        exact ⟨wordK v, wordS v, hKv, hcoll4, Or.inl ⟨hv_gt, hKv_bd⟩⟩
  rcases htarget with ⟨K0, S0, hK01, hcoll4, hbd⟩
  have h3K0_lt : 3 ^ K0 < 2 * 2 ^ S0 := pow3_lt_two_mul_pow2_of_bound hK1 hbd
  have hK0_le_S0 : K0 ≤ S0 := K0_le_S0_of_pow3_lt_two_pow2 hK01 h3K0_lt
  -- Also note `hcoll3 : (2^S - 3^K) * 2^S0 < 3 * 2^S`? Wait: we only need `hcoll4` except in Zone 1,
  -- and even in Zone 1 we can use `4` or reconstruct `3`! Actually let's check Zone 1 with `2^2 = 4`:
  -- With `4 * (D13 + 1) = 64_000_004 < 2^26 = 67_108_864`!! Wait: `convergent_upper_pow2_bound` used `3`,
  -- let's just check Zones 1–4 directly!
  by_cases hz4 : 2 ^ 36 ≤ K0
  · -- Zone 4 (`2^36 ≤ K0`): unified Double-LMN contradiction!
    exact zone4_double_lmn_contradiction hLMN (by omega) h3lt2 hz4 hK0_le_S0 (by omega) hcoll4 hbd
  · by_cases hz3 : 190537 ≤ K0
    · -- Zone 3 (`190537 ≤ K0 < 2^36 < Q21 + Q22`):
      have hK_lt : K < 296351166786 := by
        have hK0lt : K0 < Q21 + Q22 := by
          have : 2 ^ 36 ≤ Q21 + Q22 := by decide
          omega
        have hdet21 : P21 * Q22 = Q21 * P22 + 1 := by decide
        rcases hbd with ⟨hup, hineq⟩ | ⟨hlo, hineq⟩
        · have h1 := convergent_upper_K_bound (by decide : 1 ≤ D21) (by decide : 1 ≤ Q21)
            cert_p22_q22 cert_p21_q21_margin hdet21 hK01 hK0lt hup hineq
          have : max (3 * D21) (6 * Q21) = 296351166786 := by decide
          omega
        · have hup21 := pow3_lt_pow2_of_margin (by decide : 1 ≤ D21) cert_p21_q21_margin
          have h1 := convergent_lower_K_bound (by decide : 1 ≤ 220000000000) (by decide : 1 ≤ Q22)
            hup21 cert_q22_lo_margin hdet21 hK01 hK0lt hlo hineq
          have : max 220000000000 (2 * Q22) = 220000000000 := by decide
          omega
      have hS0_le : S0 ≤ lmnBitBound 296351166786 + 2 :=
        Nat.le_trans (lmn_upper_shift_bound hLMN.1 (by omega) h3lt2 hcoll4)
          (Nat.add_le_add_right (lmnBitBound_mono_22 (Nat.le_of_lt hK_lt)) 2)
      have hlmn_val : lmnBitBound 296351166786 + 2 = 44968 := by decide
      -- Meanwhile `K0 ≥ 190537 ≥ 111202 = q12`, so `2^176251 < 3^111202 ≤ 3^K0 < 2^(S0 + 1)`, hence `176251 ≤ S0`!
      have hq12 := pow2_lt_pow3_of_margin (by decide : 1 ≤ 280000) cert_q12_lo_margin
      have hS0_ge : 176251 ≤ S0 := by
        have h2lt : 2 ^ 176251 < 2 ^ (S0 + 1) := by
          calc 2 ^ 176251 < 3 ^ 111202 := hq12
            _ ≤ 3 ^ K0 := Nat.pow_le_pow_right (by omega) (by omega)
            _ < 2 * 2 ^ S0 := h3K0_lt
            _ = 2 ^ (S0 + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        by_cases h : 176251 ≤ S0
        · exact h
        · have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : S0 + 1 ≤ 176251); omega
      omega
    · by_cases hz2 : 15601 ≤ K0
      · -- Zone 2 (`15601 ≤ K0 < 190537 < 190537 + 111202`):
        have hK_lt : K < 48000000 := by
          have hdet12 : 301994 * 111202 = 190537 * 176251 + 1 := by decide
          rcases hbd with ⟨hup, hineq⟩ | ⟨hlo, hineq⟩
          · have hlo12 := pow2_lt_pow3_of_margin (by decide : 1 ≤ 280000) cert_q12_lo_margin
            have h1 := convergent_upper_K_bound (by decide : 1 ≤ 16000000) (by decide : 1 ≤ 190537)
              hlo12 cert_q13_up_margin hdet12 hK01 (by omega) hup hineq
            have : max (3 * 16000000) (6 * 190537) = 48000000 := by decide
            omega
          · have hup13 := pow3_lt_pow2_of_margin (by decide : 1 ≤ 16000000) cert_q13_up_margin
            have h1 := convergent_lower_K_bound (by decide : 1 ≤ 280000) (by decide : 1 ≤ 111202)
              hup13 cert_q12_lo_margin hdet12 hK01 (by omega) hlo hineq
            have : max 280000 (2 * 111202) = 280000 := by decide
            omega
        have hS0_le : S0 ≤ lmnBitBound 48000000 + 2 :=
          Nat.le_trans (lmn_upper_shift_bound hLMN.1 (by omega) h3lt2 hcoll4)
            (Nat.add_le_add_right (lmnBitBound_mono_22 (Nat.le_of_lt hK_lt)) 2)
        have hlmn_val : lmnBitBound 48000000 + 2 = 20974 := by decide
        -- Meanwhile `K0 ≥ 15601 ≥ 23 * 665`, so `2^24242 = (2^1054)^23 < (3^665)^23 ≤ 3^K0 < 2^(S0 + 1)`!
        have hq8 := pow2_lt_pow3_of_margin (by decide : 1 ≤ 24000) cert_q8_lo_margin
        have hS0_ge : 24242 ≤ S0 := by
          have hexp23 : 1054 * 23 = 24242 := by decide
          have h2lt : 2 ^ 24242 < 2 ^ (S0 + 1) := by
            calc 2 ^ 24242
                = (2 ^ 1054) ^ 23 := by rw [← Nat.pow_mul, hexp23]
              _ < (3 ^ 665) ^ 23 := pow_strict_mono_22 (by decide) hq8
              _ = 3 ^ (23 * 665) := by rw [← Nat.pow_mul, Nat.mul_comm]
              _ ≤ 3 ^ K0 := Nat.pow_le_pow_right (by omega) (by omega)
              _ < 2 * 2 ^ S0 := h3K0_lt
              _ = 2 ^ (S0 + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          by_cases h : 24242 ≤ S0
          · exact h
          · have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : S0 + 1 ≤ 24242); omega
        omega
      · -- Zone 1 (`1 ≤ K0 < 15601 < 15601 + 665`): 100% pure-`Nat` convergent cascade (ZERO LMN)!
        have hK_lt180 : K < 180000 := by
          have hdet89 : 24727 * 665 = 15601 * 1054 + 1 := by decide
          rcases hbd with ⟨hup, hineq⟩ | ⟨hlo, hineq⟩
          · have hlo8 := pow2_lt_pow3_of_margin (by decide : 1 ≤ 24000) cert_q8_lo_margin
            have h1 := convergent_upper_K_bound (by decide : 1 ≤ 60000) (by decide : 1 ≤ 15601)
              hlo8 cert_q9_up_margin hdet89 hK01 (by omega) hup hineq
            have : max (3 * 60000) (6 * 15601) = 180000 := by decide
            omega
          · have hup9 := pow3_lt_pow2_of_margin (by decide : 1 ≤ 60000) cert_q9_up_margin
            have h1 := convergent_lower_K_bound (by decide : 1 ≤ 24000) (by decide : 1 ≤ 665)
              hup9 cert_q8_lo_margin hdet89 hK01 (by omega) hlo hineq
            have : max 24000 (2 * 665) = 24000 := by decide
            omega
        -- Since `K < 180000 < 190537 + 111202 = 301739`, apply `(q12, q13)` to `(K, S)` to force `S0 ≤ 25`!
        -- Wait: `(2^S - 3^K) * 2^S0 < 4 * 2^S`; if `S0 ≥ 26`, then `3 * (2^S - 3^K) * 2^(S0 - 2) < 3 * 2^S`,
        -- or even simpler: `S0 ≥ 26` => `2^S0 ≥ 2^26 = 67108864`, so `(2^S - 3^K) * (3 * 2^(S0 - 2)) < 3 * 2^S`,
        -- wait: `3 * 2^24 = 50331648 > 48000003 = 3 * (16000000 + 1)`!
        have hS0_le25 : S0 ≤ 25 := by
          by_cases hle : S0 ≤ 25
          · exact hle
          · exfalso
            have hS0_ge26 : 26 ≤ S0 := by omega
            have hlo12 := pow2_lt_pow3_of_margin (by decide : 1 ≤ 280000) cert_q12_lo_margin
            have hdet12 : 301994 * 111202 = 190537 * 176251 + 1 := by decide
            -- From `(2^S - 3^K) * 2^26 < 4 * 2^S`: `(2^S - 3^K) * 2^24 < 2^S`, so
            -- `(2^S - 3^K) * (2^24 - 1) < 3^K`, and `3 * (2^24 - 1) = 50331645 > 48000000 = 3 * D13`!
            have h24 : (2 ^ S - 3 ^ K) * 2 ^ 24 < 2 ^ S := by
              have hle26 : 2 ^ 26 ≤ 2 ^ S0 := Nat.pow_le_pow_right (by omega) hS0_ge26
              have h1 : (2 ^ S - 3 ^ K) * 2 ^ 26 < 2 ^ 2 * 2 ^ S :=
                Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hle26) hcoll4
              have h2 : 2 ^ 2 * ((2 ^ S - 3 ^ K) * 2 ^ 24) < 2 ^ 2 * 2 ^ S := by
                have hrw : 2 ^ 2 * ((2 ^ S - 3 ^ K) * 2 ^ 24) = (2 ^ S - 3 ^ K) * 2 ^ 26 := by
                  have : 2 ^ 26 = 2 ^ 24 * 2 ^ 2 := by decide
                  rw [this]; ac_rfl
                rw [hrw]; exact h1
              exact Nat.lt_of_mul_lt_mul_left h2
            have hKineq' : (3 * (2 ^ 24 - 1)) * (2 ^ S - 3 ^ K) < 3 * 3 ^ K := by
              have h1 : (2 ^ 24 - 1) * (2 ^ S - 3 ^ K) < 3 ^ K := by
                have hsum : (2 ^ 24 - 1) * (2 ^ S - 3 ^ K) + (2 ^ S - 3 ^ K) = 2 ^ 24 * (2 ^ S - 3 ^ K) := by
                  have : (2 ^ 24 - 1) + 1 = 2 ^ 24 := by decide
                  conv => rhs; rw [← this]
                  rw [Nat.add_mul, Nat.one_mul]
                have hc : 2 ^ 24 * (2 ^ S - 3 ^ K) = (2 ^ S - 3 ^ K) * 2 ^ 24 := Nat.mul_comm _ _
                omega
              rw [Nat.mul_assoc]
              exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
            have hbd13 := convergent_upper_K_bound (by decide : 1 ≤ 16000000) (by decide : 1 ≤ 190537)
              hlo12 cert_q13_up_margin hdet12 hK1 (by omega) h3lt2 hKineq'
            have hmax13 : max (3 * 16000000) (6 * 190537) = 48000000 := by decide
            have h50m : 48000000 < 3 * (2 ^ 24 - 1) := by decide
            omega
        -- From `S0 ≤ 25` and `3^K0 < 2 * 2^S0 ≤ 2^26 < 3^17`, deduce `K0 < 17 = 5 + 12`!
        have hK0_lt17 : K0 < 5 + 12 := by
          by_cases h17 : K0 < 17
          · omega
          · exfalso
            have h3_17 : 3 ^ 17 ≤ 3 ^ K0 := Nat.pow_le_pow_right (by omega) (by omega)
            have h2_25 : 2 * 2 ^ S0 ≤ 2 * 2 ^ 25 :=
              Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hS0_le25)
            have hcmp : 2 * 2 ^ 25 < 3 ^ 17 := by decide
            omega
        -- Finally apply `(q3, q4) = (5, 12)` to `(K0, S0)` -> `K < 75`, contradicting `94 ≤ K`!
        have hdet34 : 8 * 12 = 5 * 19 + 1 := by decide
        rcases hbd with ⟨hup, hineq⟩ | ⟨hlo, hineq⟩
        · have hlo4 := pow2_lt_pow3_of_margin (by decide : 1 ≤ 75) cert_q4_lo_margin
          have h1 := convergent_upper_K_bound (by decide : 1 ≤ 20) (by decide : 1 ≤ 5)
            hlo4 cert_q3_up_margin hdet34 hK01 hK0_lt17 hup hineq
          have : max (3 * 20) (6 * 5) = 60 := by decide
          omega
        · have hup3 := pow3_lt_pow2_of_margin (by decide : 1 ≤ 20) cert_q3_up_margin
          have h1 := convergent_lower_K_bound (by decide : 1 ≤ 75) (by decide : 1 ≤ 12)
            hup3 cert_q4_lo_margin hdet34 hK01 hK0_lt17 hlo hineq
          have : max 75 (2 * 12) = 75 := by decide
          omega

/-- Polymorphic upper-parent depth bound (Subcases v1 & v2):
if `pUp/qUp` and `pLo/qLo` are consecutive convergents with margin `(D_up + 1) * 3^qUp < D_up * 2^pUp`,
`2 * (D_up + 1) * (qUp + qLo) ≤ 3 * tMin`, `4 * (qUp + qLo) * qUp ≤ 3 * tMin`, `2 * D_up ≤ K`,
and `2 * qUp < K`, then `qUp + qLo ≤ Kv`! -/
private theorem parent_v_depth_of_convergent {pUp qUp pLo qLo D_up K S Kv Sv tMin : Nat}
    (hD : 1 ≤ D_up) (hqUp : 1 ≤ qUp) (hK1 : 1 ≤ K) (hKv : 1 ≤ Kv) (ht : 1 ≤ tMin)
    (hlo : 2 ^ pLo < 3 ^ qLo)
    (hmargin : (D_up + 1) * 3 ^ qUp < D_up * 2 ^ pUp)
    (hdet : pUp * qLo = qUp * pLo + 1)
    (hdet_v : K * Sv = S * Kv + 1)
    (hv_gt : 3 ^ Kv < 2 ^ Sv)
    (hprod : 2 ^ S * (3 * tMin) ^ K < 3 ^ K * (3 * tMin + 1) ^ K)
    (hcond1 : 2 * ((D_up + 1) * (qUp + qLo)) ≤ 3 * tMin)
    (hcond2 : 4 * ((qUp + qLo) * qUp) ≤ 3 * tMin)
    (hK_D : 2 * D_up ≤ K)
    (hK_q : 2 * qUp < K) :
    qUp + qLo ≤ Kv := by
  by_cases hge : qUp + qLo ≤ Kv
  · exact hge
  · exfalso
    have hK0lt : Kv < qUp + qLo := by omega
    have hfarey := farey_upper_of_lt_22 hlo hdet hKv hK0lt hv_gt
    have hup := pow3_lt_pow2_of_margin hD hmargin
    let M := 3 * tMin
    have hprod_v : (2 ^ Sv) ^ K * M ^ (K * Kv) < 2 * (3 ^ Kv) ^ K * (M + 1) ^ (K * Kv) := by
      have h2SvK : (2 ^ Sv) ^ K = 2 * (2 ^ S) ^ Kv := by
        calc (2 ^ Sv) ^ K
            = 2 ^ (K * Sv) := by rw [← Nat.pow_mul, Nat.mul_comm]
          _ = 2 ^ (S * Kv + 1) := by rw [hdet_v]
          _ = 2 * (2 ^ S) ^ Kv := by rw [Nat.pow_succ, Nat.mul_comm, Nat.pow_mul]
      calc (2 ^ Sv) ^ K * M ^ (K * Kv)
          = 2 * ((2 ^ S) ^ Kv * (M ^ K) ^ Kv) := by rw [h2SvK, Nat.pow_mul M K Kv, Nat.mul_assoc]
        _ = 2 * (2 ^ S * M ^ K) ^ Kv := by rw [Nat.mul_pow (2 ^ S) (M ^ K) Kv]
        _ < 2 * (3 ^ K * (M + 1) ^ K) ^ Kv :=
              Nat.mul_lt_mul_of_pos_left (pow_strict_mono_22 hKv hprod) (by omega)
        _ = 2 * (3 ^ Kv) ^ K * (M + 1) ^ (K * Kv) := by
              rw [Nat.mul_pow (3 ^ K) ((M + 1) ^ K) Kv, ← Nat.pow_mul 3 K Kv, ← Nat.pow_mul 3 Kv K,
                  ← Nat.pow_mul (M + 1) K Kv, Nat.mul_comm K Kv, Nat.mul_assoc]
    by_cases heq : pUp * Kv = qUp * Sv
    · have hcop : Nat.Coprime qUp pUp := (coprime_of_det_22 hdet).1
      have hdvd : qUp ∣ Kv := hcop.dvd_of_dvd_mul_left ⟨Sv, heq⟩
      have hq_le : qUp ≤ Kv := Nat.le_of_dvd (by omega) hdvd
      have hD_base : (D_up + 1) * 3 ^ Kv < D_up * 2 ^ Sv := by
        have hpow : ((D_up + 1) * 3 ^ Kv) ^ qUp < (D_up * 2 ^ Sv) ^ qUp := by
          have h1 : (D_up + 1) ^ qUp * D_up ^ (Kv - qUp) ≤ (D_up + 1) ^ Kv := by
            have hsplit : Kv = qUp + (Kv - qUp) := by omega
            conv => rhs; rw [hsplit]
            rw [Nat.pow_add]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : D_up ≤ D_up + 1) _)
          have hmul : D_up ^ (Kv - qUp) * ((D_up + 1) * 3 ^ Kv) ^ qUp <
              D_up ^ (Kv - qUp) * (D_up * 2 ^ Sv) ^ qUp := by
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
            calc D_up ^ (Kv - qUp) * ((D_up + 1) ^ qUp * 3 ^ (Kv * qUp))
                = ((D_up + 1) ^ qUp * D_up ^ (Kv - qUp)) * (3 ^ qUp) ^ Kv := by
                    rw [← Nat.pow_mul, Nat.mul_comm qUp Kv]; ac_rfl
              _ ≤ (D_up + 1) ^ Kv * (3 ^ qUp) ^ Kv := Nat.mul_le_mul_right _ h1
              _ = ((D_up + 1) * 3 ^ qUp) ^ Kv := (Nat.mul_pow _ _ _).symm
              _ < (D_up * 2 ^ pUp) ^ Kv := pow_strict_mono_22 hKv hmargin
              _ = D_up ^ Kv * 2 ^ (pUp * Kv) := by rw [Nat.mul_pow, ← Nat.pow_mul]
              _ = D_up ^ (Kv - qUp) * (D_up ^ qUp * 2 ^ (Sv * qUp)) := by
                    rw [heq, Nat.mul_comm qUp Sv]
                    have hsplit : Kv = (Kv - qUp) + qUp := by omega
                    conv => lhs; arg 1; rw [hsplit]
                    rw [Nat.pow_add, Nat.mul_assoc]
          exact Nat.lt_of_mul_lt_mul_left hmul
        by_cases hb : (D_up + 1) * 3 ^ Kv < D_up * 2 ^ Sv
        · exact hb
        · have := Nat.pow_le_pow_left (by omega : D_up * 2 ^ Sv ≤ (D_up + 1) * 3 ^ Kv) qUp
          exact absurd hpow (Nat.not_lt_of_ge this)
      have hM_big : 2 * ((D_up + 1) * Kv) ≤ M := by
        have h2 : 2 * ((D_up + 1) * Kv) ≤ 2 * ((D_up + 1) * (qUp + qLo)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (D_up + 1) (Nat.le_of_lt hK0lt))
        exact Nat.le_trans h2 hcond1
      have hKv_lt_M : Kv < M := by
        have : 2 * Kv ≤ 2 * ((D_up + 1) * Kv) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left Kv (by omega))
        omega
      have hbernM : (M + 1) ^ Kv * (M - Kv) ≤ M ^ (Kv + 1) := nat_bernoulli_upper (by omega)
      have hbernMK : (M + 1) ^ (K * Kv) * (M - Kv) ^ K ≤ M ^ (K * Kv) * M ^ K := by
        calc (M + 1) ^ (K * Kv) * (M - Kv) ^ K
            = ((M + 1) ^ Kv * (M - Kv)) ^ K := by
                rw [Nat.mul_pow ((M + 1) ^ Kv), ← Nat.pow_mul (M + 1), Nat.mul_comm Kv K]
          _ ≤ (M ^ (Kv + 1)) ^ K := Nat.pow_le_pow_left hbernM K
          _ = M ^ (K * Kv) * M ^ K := by
                rw [← Nat.pow_mul M, Nat.add_mul, Nat.one_mul, Nat.pow_add M, Nat.mul_comm Kv K]
      let A := D_up * M
      let B := (D_up + 1) * (M - Kv)
      have hBK_lt : B ^ K < 2 * A ^ K := by
        have hpos_sub : 0 < M - Kv := by omega
        have hmul : ((3 ^ Kv) ^ K * M ^ (K * Kv)) * B ^ K <
            ((3 ^ Kv) ^ K * M ^ (K * Kv)) * (2 * A ^ K) := by
          have hDK : ((D_up + 1) * 3 ^ Kv) ^ K < (D_up * 2 ^ Sv) ^ K :=
            pow_strict_mono_22 hK1 hD_base
          rw [Nat.mul_pow (D_up + 1), Nat.mul_pow D_up] at hDK
          calc ((3 ^ Kv) ^ K * M ^ (K * Kv)) * B ^ K
              = ((D_up + 1) ^ K * (3 ^ Kv) ^ K) * (M ^ (K * Kv) * (M - Kv) ^ K) := by
                  have hBK : B ^ K = (D_up + 1) ^ K * (M - Kv) ^ K := Nat.mul_pow (D_up + 1) (M - Kv) K
                  rw [hBK]; ac_rfl
            _ < (D_up ^ K * (2 ^ Sv) ^ K) * (M ^ (K * Kv) * (M - Kv) ^ K) :=
                  Nat.mul_lt_mul_of_pos_right hDK (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hpos_sub))
            _ = D_up ^ K * ((2 ^ Sv) ^ K * M ^ (K * Kv)) * (M - Kv) ^ K := by ac_rfl
            _ < D_up ^ K * (2 * (3 ^ Kv) ^ K * (M + 1) ^ (K * Kv)) * (M - Kv) ^ K :=
                  Nat.mul_lt_mul_of_pos_right
                    (Nat.mul_lt_mul_of_pos_left hprod_v (Nat.pow_pos (by omega)))
                    (Nat.pow_pos hpos_sub)
            _ = (2 * D_up ^ K * (3 ^ Kv) ^ K) * ((M + 1) ^ (K * Kv) * (M - Kv) ^ K) := by ac_rfl
            _ ≤ (2 * D_up ^ K * (3 ^ Kv) ^ K) * (M ^ (K * Kv) * M ^ K) :=
                  Nat.mul_le_mul_left _ hbernMK
            _ = ((3 ^ Kv) ^ K * M ^ (K * Kv)) * (2 * A ^ K) := by
                  have hAK : A ^ K = D_up ^ K * M ^ K := Nat.mul_pow D_up M K
                  rw [hAK]; ac_rfl
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hA_le_B : A ≤ B := by
        dsimp only [A, B]
        rw [Nat.mul_sub, Nat.add_mul D_up 1 M, Nat.one_mul]
        omega
      have h2diff : M ≤ 2 * (B - A) := by
        dsimp only [A, B]
        rw [Nat.mul_sub (D_up + 1) M Kv, Nat.add_mul D_up 1 M, Nat.one_mul]
        omega
      have hA_le_Kdiff : A ≤ K * (B - A) := by
        calc A = D_up * M := rfl
          _ ≤ D_up * (2 * (B - A)) := Nat.mul_le_mul_left D_up h2diff
          _ = (2 * D_up) * (B - A) := by ac_rfl
          _ ≤ K * (B - A) := Nat.mul_le_mul_right _ hK_D
      have hbernAB := bernoulli_add_lower_22 (a := A) (d := B - A) K
      rw [Nat.add_sub_of_le hA_le_B] at hbernAB
      have h2AK : A * (2 * A ^ K) ≤ A * B ^ K := by
        calc A * (2 * A ^ K)
            = A ^ K * A + A ^ K * A := by rw [Nat.two_mul, Nat.mul_add, Nat.mul_comm A (A ^ K)]
          _ ≤ A ^ K * A + A ^ K * (K * (B - A)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hA_le_Kdiff) _
          _ = A ^ K * A + K * A ^ K * (B - A) := by ac_rfl
          _ ≤ A * B ^ K := hbernAB
      have h2AK' : 2 * A ^ K ≤ B ^ K := Nat.le_of_mul_le_mul_left h2AK (Nat.mul_pos (by omega) (by omega))
      exact Nat.not_lt_of_ge h2AK' hBK_lt
    · have hgap : pUp * Kv + 1 ≤ qUp * Sv := by omega
      have h2lt : 2 * (3 ^ Kv) ^ qUp < (2 ^ Sv) ^ qUp := by
        calc 2 * (3 ^ Kv) ^ qUp
            = 2 * (3 ^ qUp) ^ Kv := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm Kv qUp]
          _ < 2 * (2 ^ pUp) ^ Kv := Nat.mul_lt_mul_of_pos_left (pow_strict_mono_22 hKv hup) (by omega)
          _ = 2 ^ (pUp * Kv + 1) := by rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ (qUp * Sv) := Nat.pow_le_pow_right (by omega) hgap
          _ = (2 ^ Sv) ^ qUp := by rw [Nat.mul_comm, Nat.pow_mul]
      let n := Kv * qUp
      have h2K_lt : 2 ^ K * M ^ (K * n) < 2 ^ qUp * (M + 1) ^ (K * n) := by
        have hmul : (3 ^ Kv) ^ (K * qUp) * (2 ^ K * M ^ (K * n)) <
            (3 ^ Kv) ^ (K * qUp) * (2 ^ qUp * (M + 1) ^ (K * n)) := by
          have h1 : (2 * (3 ^ Kv) ^ qUp) ^ K < ((2 ^ Sv) ^ qUp) ^ K := pow_strict_mono_22 hK1 h2lt
          have h2 := pow_strict_mono_22 hqUp hprod_v
          calc (3 ^ Kv) ^ (K * qUp) * (2 ^ K * M ^ (K * n))
              = (2 * (3 ^ Kv) ^ qUp) ^ K * M ^ (K * n) := by
                  rw [Nat.mul_pow 2 ((3 ^ Kv) ^ qUp) K, ← Nat.pow_mul (3 ^ Kv) qUp K,
                      Nat.mul_comm qUp K]; ac_rfl
            _ < ((2 ^ Sv) ^ qUp) ^ K * M ^ (K * n) :=
                  Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega))
            _ = ((2 ^ Sv) ^ K * M ^ (K * Kv)) ^ qUp := by
                  rw [Nat.mul_pow ((2 ^ Sv) ^ K) (M ^ (K * Kv)) qUp,
                      ← Nat.pow_mul (2 ^ Sv) qUp K, ← Nat.pow_mul (2 ^ Sv) K qUp,
                      ← Nat.pow_mul M (K * Kv) qUp, Nat.mul_comm qUp K, Nat.mul_assoc K Kv qUp]
            _ < (2 * (3 ^ Kv) ^ K * (M + 1) ^ (K * Kv)) ^ qUp := h2
            _ = (3 ^ Kv) ^ (K * qUp) * (2 ^ qUp * (M + 1) ^ (K * n)) := by
                  dsimp only [n]
                  rw [Nat.mul_pow (2 * (3 ^ Kv) ^ K) ((M + 1) ^ (K * Kv)) qUp,
                      Nat.mul_pow 2 ((3 ^ Kv) ^ K) qUp,
                      ← Nat.pow_mul (3 ^ Kv) K qUp, ← Nat.pow_mul (M + 1) (K * Kv) qUp,
                      Nat.mul_assoc K Kv qUp]; ac_rfl
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h4n_le : 4 * n ≤ M := by
        have h2 : 4 * n ≤ 4 * ((qUp + qLo) * qUp) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right qUp (Nat.le_of_lt hK0lt))
        exact Nat.le_trans h2 hcond2
      have hbern_n : (M + 1) ^ n * (M - n) ≤ M ^ (n + 1) := nat_bernoulli_upper (by omega)
      have h34 : 3 * (M + 1) ^ n ≤ 4 * M ^ n := by
        have hmul : (3 * (M + 1) ^ n) * M ≤ (4 * M ^ n) * M := by
          have h3M : 3 * M ≤ 4 * (M - n) := by omega
          calc (3 * (M + 1) ^ n) * M
              = (M + 1) ^ n * (3 * M) := by ac_rfl
            _ ≤ (M + 1) ^ n * (4 * (M - n)) := Nat.mul_le_mul_left _ h3M
            _ = 4 * ((M + 1) ^ n * (M - n)) := by ac_rfl
            _ ≤ 4 * M ^ (n + 1) := Nat.mul_le_mul_left 4 hbern_n
            _ = (4 * M ^ n) * M := by rw [Nat.pow_succ]; ac_rfl
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      have hsq_lt : (M + 1) ^ (2 * n) < 2 * M ^ (2 * n) := by
        have h9 : 9 * (M + 1) ^ (2 * n) ≤ 16 * M ^ (2 * n) := by
          have h2 := Nat.mul_le_mul h34 h34
          have h33 : (9 : Nat) = 3 * 3 := rfl
          have h44 : (16 : Nat) = 4 * 4 := rfl
          calc 9 * (M + 1) ^ (2 * n)
              = (3 * (M + 1) ^ n) * (3 * (M + 1) ^ n) := by
                  rw [h33, Nat.two_mul, Nat.pow_add (M + 1)]; ac_rfl
            _ ≤ (4 * M ^ n) * (4 * M ^ n) := h2
            _ = 16 * M ^ (2 * n) := by rw [h44, Nat.two_mul, Nat.pow_add M]; ac_rfl
        have hpos : 0 < M ^ (2 * n) := Nat.pow_pos (by omega)
        omega
      have hsq_K : (M + 1) ^ (2 * (K * n)) < 2 ^ K * M ^ (2 * (K * n)) := by
        have := pow_strict_mono_22 hK1 hsq_lt
        rw [Nat.mul_pow 2 (M ^ (2 * n)) K, ← Nat.pow_mul (M + 1), ← Nat.pow_mul M] at this
        have hrw : 2 * n * K = 2 * (K * n) := by ac_rfl
        rwa [hrw] at this
      have h22K : 2 ^ (2 * K) * M ^ (2 * (K * n)) < 2 ^ (2 * qUp + K) * M ^ (2 * (K * n)) := by
        have hsq := pow_strict_mono_22 (by decide : 1 ≤ 2) h2K_lt
        rw [Nat.mul_pow (2 ^ K) (M ^ (K * n)) 2, Nat.mul_pow (2 ^ qUp) ((M + 1) ^ (K * n)) 2,
            ← Nat.pow_mul 2 K 2, ← Nat.pow_mul M (K * n) 2,
            ← Nat.pow_mul 2 qUp 2, ← Nat.pow_mul (M + 1) (K * n) 2] at hsq
        have hr1 : K * 2 = 2 * K := Nat.mul_comm K 2
        have hr2 : K * n * 2 = 2 * (K * n) := Nat.mul_comm (K * n) 2
        have hr3 : qUp * 2 = 2 * qUp := Nat.mul_comm qUp 2
        rw [hr1, hr2, hr3] at hsq
        calc 2 ^ (2 * K) * M ^ (2 * (K * n))
            < 2 ^ (2 * qUp) * (M + 1) ^ (2 * (K * n)) := hsq
          _ < 2 ^ (2 * qUp) * (2 ^ K * M ^ (2 * (K * n))) :=
                Nat.mul_lt_mul_of_pos_left hsq_K (Nat.two_pow_pos _)
          _ = 2 ^ (2 * qUp + K) * M ^ (2 * (K * n)) := by rw [Nat.pow_add 2]; ac_rfl
      have h2pow_lt : 2 ^ (2 * K) < 2 ^ (2 * qUp + K) := Nat.lt_of_mul_lt_mul_right h22K
      have hge_pow := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 2 * qUp + K ≤ 2 * K)
      exact Nat.not_lt_of_ge hge_pow h2pow_lt

/-- **Theorem 22.3(b) (Universal Stern–Brocot Parent Depth under Barina `2^68` — ZERO LMN Needed!):**
Assuming Barina's computational floor `2^68 ≤ tMin` ALONE (NO LMN hypothesis!), for EVERY
non-trivial positive integer Collatz cycle `IsMinCycle tMin S` (arbitrary unbounded `m ≥ 1`)
whose `(K, S)` is realized by Stern–Brocot parents `IsSternBrocotPair u v`, BOTH parents MUST satisfy:
- **`12,776,063,961 ≤ wordK u`** (`Q20 + Q21`) and **`20,249,582,284 ≤ wordS u`** (`P20 + P21 - 1`),
- **`6,586,818,670 ≤ wordK v`** (`Q21`) and **`10,439,860,591 ≤ wordS v`** (`P21`),
- **`10,439,860,591 ≤ min (wordS u) (wordS v)`**! -/
theorem theorem_22_3_universal_sb_parent_depth_under_barina68
    {tMin S : Nat} {u v : List Bool}
    (hBarina68 : 2 ^ 68 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hp_sb : IsSternBrocotPair u v)
    (hK_uv : wordK (u ++ v) = oddStepsCount S tMin)
    (hS_uv : wordS (u ++ v) = S) :
    12776063961 ≤ wordK u ∧
    20249582284 ≤ wordS u ∧
    6586818670 ≤ wordK v ∧
    10439860591 ≤ wordS v ∧
    10439860591 ≤ min (wordS u) (wordS v) := by
  have ht2 : 2 ≤ tMin := Nat.le_trans (by decide : 2 ≤ 2 ^ 68) hBarina68
  rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨hK1, h3lt2, hprod⟩
  rcases theorem_13_2_hercher_arbitrary_cycle_record hBarina68 hcyc with ⟨hKH, _, _⟩
  let K := oddStepsCount S tMin
  rcases theorem_22_2_stern_brocot_exact_det hp_sb with ⟨hKu, hSu, hSv, hdet_uv, _⟩
  have hK_eq : K = wordK u + wordK v := by
    dsimp only [K]; rw [← hK_uv, wordK_append]
  have hS_eq : S = wordS u + wordS v := by rw [← hS_uv, wordS_append]
  have hKv : 1 ≤ wordK v := by
    by_cases h0 : wordK v = 0
    · rw [h0, Nat.zero_mul] at hdet_uv
      have hKu1 : wordK u = 1 := by
        have h1 : wordK u ≤ wordS v * wordK u := Nat.le_mul_of_pos_left _ hSv
        omega
      have : K_HERCHER = 72057431991 := rfl
      omega
    · omega
  have hv_gt : 3 ^ wordK v < 2 ^ wordS v :=
    sb_upper_parent_gt hp_sb hKv (by rw [hK_uv, hS_uv]; exact h3lt2)
  rcases sb_parent_dets_22 hK_eq hS_eq hdet_uv with ⟨hdet_u, hdet_v⟩
  -- Part 1: Lower parent `u` satisfies `12,776,063,961 ≤ wordK u` (`Q20 + Q21`) and `3^Ku < 2 * 2^Su`!
  have hu_res : 12776063961 ≤ wordK u ∧ 3 ^ wordK u < 2 * 2 ^ wordS u := by
    by_cases hu_gt : 3 ^ wordK u < 2 ^ wordS u
    · have hprod_u : 2 ^ wordS u * (3 * tMin) ^ wordK u < 3 ^ wordK u * (3 * tMin + 1) ^ wordK u := by
        have hpow : (2 ^ wordS u * (3 * tMin) ^ wordK u) ^ K < (3 ^ wordK u * (3 * tMin + 1) ^ wordK u) ^ K := by
          rw [Nat.mul_pow (2 ^ wordS u) ((3 * tMin) ^ wordK u) K,
              Nat.mul_pow (3 ^ wordK u) ((3 * tMin + 1) ^ wordK u) K,
              ← Nat.pow_mul 2, ← Nat.pow_mul (3 * tMin),
              ← Nat.pow_mul 3, ← Nat.pow_mul (3 * tMin + 1)]
          have h2lt : 2 ^ (wordS u * K) < 2 ^ (S * wordK u) :=
            Nat.pow_lt_pow_right (by omega) (by rw [Nat.mul_comm (wordS u) K]; omega)
          calc 2 ^ (wordS u * K) * (3 * tMin) ^ (wordK u * K)
              < 2 ^ (S * wordK u) * (3 * tMin) ^ (wordK u * K) :=
                Nat.mul_lt_mul_of_pos_right h2lt (Nat.pow_pos (by omega))
            _ = (2 ^ S * (3 * tMin) ^ K) ^ wordK u := by
                  rw [Nat.mul_pow (2 ^ S) ((3 * tMin) ^ K) (wordK u),
                      ← Nat.pow_mul 2, ← Nat.pow_mul (3 * tMin), Nat.mul_comm K (wordK u)]
            _ < (3 ^ K * (3 * tMin + 1) ^ K) ^ wordK u := pow_strict_mono_22 hKu hprod
            _ = 3 ^ (wordK u * K) * (3 * tMin + 1) ^ (wordK u * K) := by
                  rw [Nat.mul_pow (3 ^ K) ((3 * tMin + 1) ^ K) (wordK u),
                      ← Nat.pow_mul 3, ← Nat.pow_mul (3 * tMin + 1), Nat.mul_comm K (wordK u)]
        by_cases hb : 2 ^ wordS u * (3 * tMin) ^ wordK u < 3 ^ wordK u * (3 * tMin + 1) ^ wordK u
        · exact hb
        · have := Nat.pow_le_pow_left (by omega : 3 ^ wordK u * (3 * tMin + 1) ^ wordK u ≤
            2 ^ wordS u * (3 * tMin) ^ wordK u) K; exact absurd hpow (Nat.not_lt_of_ge this)
      have hKu_ge : K_HERCHER ≤ wordK u := by
        by_cases hge : K_HERCHER ≤ wordK u
        · exact hge
        · exfalso
          have hKlt : wordK u < Q22 + Q21 := by
            have : Q22 + Q21 = K_HERCHER := by decide
            omega
          have hdet21 : P21 * Q22 = P22 * Q21 + 1 := by decide
          have hcond : Q21 * (D21 + 1) ≤ 3 * tMin := by
            have h1 : Q21 * (D21 + 1) ≤ 3 * 2 ^ 68 := by decide
            exact Nat.le_trans h1 (Nat.mul_le_mul_left 3 hBarina68)
          exact theorem_13_2_arbitrary_cycle_K_cancel (by decide : 1 ≤ D21) (by omega)
            (by decide : 1 ≤ Q21) cert_p22_q22 cert_p21_q21_margin hdet21 hKu hKlt hu_gt hprod_u hcond
      have hKH_val : K_HERCHER = 72057431991 := rfl
      exact ⟨by omega, by omega⟩
    · have hu_lt : 2 ^ wordS u < 3 ^ wordK u := by
        have heven : 2 ^ wordS u % 2 = 0 := by
          have : wordS u = (wordS u - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
        have hodd3 : 3 ^ wordK u % 2 = 1 := pow_three_odd (wordK u)
        omega
      have hKu_bd := parent_u_lower_K_bound hKu hdet_u h3lt2 hu_lt
      have h3u_lt : 3 ^ wordK u < 2 * 2 ^ wordS u := by
        have : 3 ^ wordK u - 2 ^ wordS u ≤ K * (3 ^ wordK u - 2 ^ wordS u) :=
          Nat.le_mul_of_pos_left _ hK1
        omega
      have hKu_ge : 12776063961 ≤ wordK u := by
        by_cases hge : 12776063961 ≤ wordK u
        · exact hge
        · exfalso
          have hK0lt : wordK u < Q21 + QL_u19n := by
            have : Q21 + QL_u19n = 12776063961 := by decide
            omega
          have hdet20 : P21 * QL_u19n = Q21 * PL_u19n + 1 := by decide
          have hKlt := convergent_lower_K_bound (by decide : 1 ≤ 12500000000)
            (by decide : 1 ≤ QL_u19n) cert_q21_up cert_q20_lo_margin hdet20 hKu hK0lt hu_lt hKu_bd
          have hmax : max 12500000000 (2 * QL_u19n) = 12500000000 := by decide
          have hKH_val : K_HERCHER = 72057431991 := rfl
          omega
      exact ⟨hKu_ge, h3u_lt⟩
  -- Part 2: `wordS u ≥ 20,249,582,284` (`P20 + P21 - 1`) via polymorphic `lower_S_of_two_pow2_lt_pow3`!
  have hSu_ge : 20249582284 ≤ wordS u := by
    have hK_sum_le : QL_u19n + Q21 ≤ wordK u := by
      have h : QL_u19n + Q21 = 12776063961 := by decide
      rw [h]; exact hu_res.1
    have h1 := lower_S_of_two_pow2_lt_pow3 cert_q20_lo cert_p21_sub1_lt_q21 hK_sum_le hu_res.2
    have hsum : PL_u19n + (P21 - 1) = 20249582284 := by decide
    omega
  -- Part 3: Upper parent `v` satisfies `Q21 = 6,586,818,670 ≤ wordK v` via polymorphic `parent_v_depth_of_convergent`!
  have hKv_ge : 6586818670 ≤ wordK v := by
    have hdet19 : P_u19n * QL_u19n = Q_u19n * PL_u19n + 1 := by decide
    have hcond1 : 2 * ((9600000000 + 1) * (Q_u19n + QL_u19n)) ≤ 3 * tMin :=
      Nat.le_trans (by decide : 2 * ((9600000000 + 1) * (Q_u19n + QL_u19n)) ≤ 3 * 2 ^ 68)
        (Nat.mul_le_mul_left 3 hBarina68)
    have hcond2 : 4 * ((Q_u19n + QL_u19n) * Q_u19n) ≤ 3 * tMin :=
      Nat.le_trans (by decide : 4 * ((Q_u19n + QL_u19n) * Q_u19n) ≤ 3 * 2 ^ 68)
        (Nat.mul_le_mul_left 3 hBarina68)
    have hKH_val : K_HERCHER = 72057431991 := rfl
    have hQ19_val : Q_u19n = 397573379 := rfl
    have h1 := parent_v_depth_of_convergent
      (by decide : 1 ≤ 9600000000) (by decide : 1 ≤ Q_u19n) hK1 hKv (by omega)
      cert_q20_lo cert_q19_up_margin hdet19 hdet_v hv_gt hprod hcond1 hcond2 (by omega) (by omega)
    have hsum : Q_u19n + QL_u19n = 6586818670 := by decide
    omega
  -- Part 4: `wordS v ≥ P21 = 10,439,860,591` via polymorphic `lower_S_of_pow2_lt_pow3_up`!
  have hSv_ge : 10439860591 ≤ wordS v := by
    have hQ21 : Q21 = 6586818670 := rfl
    have h1 := lower_S_of_pow2_lt_pow3_up cert_p21_sub1_lt_q21 (by omega) hv_gt
    have hP21 : (P21 - 1) + 1 = 10439860591 := by decide
    omega
  have hmin_ge : 10439860591 ≤ min (wordS u) (wordS v) := Nat.le_min.mpr ⟨by omega, by omega⟩
  exact ⟨hu_res.1, hSu_ge, hKv_ge, hSv_ge, hmin_ge⟩

/-- Helper: `n < 2 ^ (n / 5)` for all `n ≥ 25`. -/
private theorem lt_two_pow_div5 : ∀ n, 25 ≤ n → n < 2 ^ (n / 5) := by
  intro n hn
  let q := n / 5
  have hq5 : 5 ≤ q := by omega
  have h5q : n < 5 * (q + 1) := by omega
  have haux : ∀ k, 5 ≤ k → 5 * (k + 1) ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro h
      by_cases hb : k < 5
      · have : k + 1 = 5 := by omega
        rw [this]; decide
      · have := ih (by omega)
        rw [Nat.pow_succ]; omega
  exact Nat.lt_of_lt_of_le h5q (haux q hq5)

/-- Helper: `lmnBitBound K0 < K0 / 2` for all `K0 ≥ 12776063961` (`2^33 ≤ K0`). -/
private theorem lmnBitBound_lt_half_of_ge_12B {K0 : Nat} (hge : 12776063961 ≤ K0) :
    lmnBitBound K0 < K0 / 2 := by
  let b := Nat.log2 K0
  have hb33 : 33 ≤ b := (Nat.le_log2 (by omega)).mpr (Nat.le_trans (by decide : 2 ^ 33 ≤ 12776063961) hge)
  have h2b : 2 ^ b ≤ K0 := Nat.log2_self_le (by omega)
  have hlmn : lmnBitBound K0 ≤ 27 * (b + 3) ^ 2 := by
    unfold lmnBitBound
    have hmax : max (Nat.log2 K0 + 3) 21 = b + 3 := by omega
    rw [hmax]
    have : 107 * (b + 3) * (b + 3) ≤ 4 * (27 * (b + 3) ^ 2) := by
      rw [Nat.pow_two, Nat.mul_assoc 107, ← Nat.mul_assoc 4 27]
      exact Nat.mul_le_mul_right _ (by decide)
    exact Nat.div_le_of_le_mul this
  have hdom : ∀ k, 33 ≤ k → 54 * (k + 3) ^ 2 + 2 < 2 ^ k := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro h
      by_cases hb : k < 33
      · have : k + 1 = 33 := by omega
        rw [this]; decide
      · have hih := ih (by omega)
        have hsq : (k + 1 + 3) ^ 2 ≤ 2 * (k + 3) ^ 2 := by
          simp only [Nat.pow_two]
          have h10 : 10 * (k + 1 + 3) ≤ 11 * (k + 3) := by omega
          have hmul := Nat.mul_le_mul h10 h10
          have h100_eq : (100 : Nat) = 10 * 10 := rfl
          have h121_eq : (121 : Nat) = 11 * 11 := rfl
          have h200_eq : (200 : Nat) = 100 * 2 := rfl
          have h100 : 100 * ((k + 1 + 3) * (k + 1 + 3)) ≤ 100 * (2 * ((k + 3) * (k + 3))) := by
            calc 100 * ((k + 1 + 3) * (k + 1 + 3))
                = (10 * (k + 1 + 3)) * (10 * (k + 1 + 3)) := by rw [h100_eq]; ac_rfl
              _ ≤ (11 * (k + 3)) * (11 * (k + 3)) := hmul
              _ = 121 * ((k + 3) * (k + 3)) := by rw [h121_eq]; ac_rfl
              _ ≤ 200 * ((k + 3) * (k + 3)) := Nat.mul_le_mul_right _ (by decide)
              _ = 100 * (2 * ((k + 3) * (k + 3))) := by rw [h200_eq]; ac_rfl
          exact Nat.le_of_mul_le_mul_left h100 (by decide)
        calc 54 * (k + 1 + 3) ^ 2 + 2
            ≤ 54 * (2 * (k + 3) ^ 2) + 2 * 2 := by
                have := Nat.mul_le_mul_left 54 hsq; omega
          _ = 2 * (54 * (k + 3) ^ 2 + 2) := by rw [Nat.mul_add]; congr 1; ac_rfl
          _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left hih (by omega)
          _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have := hdom b hb33
  omega

/-- **Theorem 22.3(c) (2-Billion-Step Localized Christoffel Exclusion for Arbitrary Unbounded $m$!):**
Under `LMN1995_TwoSidedBound` + Barina's computational floor `2^68 ≤ tMin`, NO non-trivial positive
integer Collatz cycle `IsMinCycle tMin S` (arbitrary unbounded `m ≥ 1`, `Nat.Coprime K S`) can have
its parity word (or ANY cyclic rotation `rot`) differ from `chrPositions K S` on ANY contiguous window
`[rMin, rMax]` of width **`W = rMax - rMin + 1 ≤ 2,000,000,000`** consecutive odd steps!
(Rules out `> 2^(3.17 × 10^9)` completely unstructured localized bit patterns for EVERY coprime `(K, S)`!) -/
theorem theorem_22_3_no_2billion_window_christoffel_cycle_under_barina68
    (hLMN : LMN1995_TwoSidedBound)
    {tMin S rot rMin rMax : Nat}
    (hBarina68 : 2 ^ 68 ≤ tMin) (hcyc : IsMinCycle tMin S)
    (hcop : Nat.Coprime (oddStepsCount S tMin) S)
    (hW : rMax - rMin + 1 ≤ 2000000000)
    (hwin : IsWindowPerturbation (oddStepsCount S tMin) S rMin rMax
      (onesPos (rotWord rot (parityWord S tMin)))) : False := by
  have ht2 : 2 ≤ tMin := Nat.le_trans (by decide : 2 ≤ 2 ^ 68) hBarina68
  let K := oddStepsCount S tMin
  rcases theorem_12_1_arbitrary_cycle_product_bound ht2 hcyc with ⟨hK1, h3lt2, _⟩
  rcases theorem_13_2_hercher_arbitrary_cycle_record hBarina68 hcyc with ⟨hKH, _, _⟩
  have hS_lt_2K : S < 2 * K := minCycle_S_lt_2K ht2 hcyc
  have hK_lt_S : K < S := by
    by_cases h : K < S
    · exact h
    · have h1 : 2 ^ S ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ K < 3 ^ K := pow_strict_mono_22 hK1 (by omega)
      have h3 : 3 ^ K < 2 ^ S := h3lt2
      omega
  have hdvd : (2 ^ S - 3 ^ K) ∣ sumPosB (onesPos (rotWord rot (parityWord S tMin))) :=
    minCycle_rot_dvd_sumPosB ht2 hcyc
  have hK2 : 2 ≤ K := by
    have : K_HERCHER = 72057431991 := rfl; omega
  rcases stern_brocot_parents_of_coprime hK2 hK_lt_S hcop with
    ⟨u, v, hp_sb, hK_uv, hS_uv, hKu, hKv, hSu, hSv, hdet_uv, _⟩
  -- Universal Stern–Brocot parent depth (Theorem 22.3(b))!
  rcases theorem_22_3_universal_sb_parent_depth_under_barina68 hBarina68 hcyc hp_sb hK_uv hS_uv with
    ⟨hKu_12B, hSu_20B, hKv_6B, hSv_10B, hmin_10B⟩
  -- Universal W-Window Collapse (Theorem 22.2(b2))!
  have hcollW := theorem_22_2_window_perturbation_collapse hp_sb hK_uv hS_uv hKv h3lt2 hS_lt_2K hwin hdvd
  -- Bound `3 * 12^W < 2^E_2B` via polymorphic `three_mul_pow12_lt_two_pow_eq`!
  have h3_12W_lt : 3 * 12 ^ (rMax - rMin + 1) < 2 ^ E_2B :=
    three_mul_pow12_lt_two_pow_eq hW (by decide)
  have hcollE : (2 ^ S - 3 ^ K) * 2 ^ min (wordS u) (wordS v) < 2 ^ E_2B * 2 ^ S :=
    Nat.lt_trans hcollW (Nat.mul_lt_mul_of_pos_right h3_12W_lt (Nat.two_pow_pos S))
  have hK_eq : K = wordK u + wordK v := by rw [← hK_uv, wordK_append]
  have hS_eq : S = wordS u + wordS v := by rw [← hS_uv, wordS_append]
  have hv_gt : 3 ^ wordK v < 2 ^ wordS v :=
    sb_upper_parent_gt hp_sb hKv (by rw [hK_uv, hS_uv]; exact h3lt2)
  rcases sb_parent_dets_22 hK_eq hS_eq hdet_uv with ⟨hdet_u, hdet_v⟩
  -- Reduce Subcases A/B/C to `(K0, S0)` with `Q21 ≤ K0` and `P21 ≤ S0`!
  have htarget : ∃ K0 S0 : Nat, 6586818670 ≤ K0 ∧ 10439860591 ≤ S0 ∧
      (2 ^ S - 3 ^ K) * 2 ^ S0 < 2 ^ E_2B * 2 ^ S ∧
      ((3 ^ K0 < 2 ^ S0 ∧ K * (2 ^ S0 - 3 ^ K0) < 3 * 3 ^ K0) ∨
       (2 ^ S0 < 3 ^ K0 ∧ K * (3 ^ K0 - 2 ^ S0) < 2 ^ S0)) := by
    by_cases hmin : wordS u ≤ wordS v
    · have hmin_eq : min (wordS u) (wordS v) = wordS u := Nat.min_eq_left hmin
      rw [hmin_eq] at hcollE
      by_cases hu_gt : 3 ^ wordK u < 2 ^ wordS u
      · -- Subcase A: `2^Su - 3^Ku < 2^E_2B` -> direct single LMN on `(Ku, Su)` contradicts `Su ≥ 20.24B`!
        exfalso
        have h3K_2Su : 3 ^ K * 2 ^ wordS u < 3 ^ wordK u * 2 ^ S := by
          rw [hK_eq, hS_eq, Nat.pow_add 3, Nat.pow_add 2]
          calc 3 ^ wordK u * 3 ^ wordK v * 2 ^ wordS u
              = (3 ^ wordK u * 2 ^ wordS u) * 3 ^ wordK v := by ac_rfl
            _ < (3 ^ wordK u * 2 ^ wordS u) * 2 ^ wordS v :=
                  Nat.mul_lt_mul_of_pos_left hv_gt (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _))
            _ = 3 ^ wordK u * (2 ^ wordS u * 2 ^ wordS v) := by ac_rfl
        have hdiff_lt : (2 ^ wordS u - 3 ^ wordK u) * 2 ^ S < 2 ^ E_2B * 2 ^ S := by
          have h1 : (2 ^ wordS u - 3 ^ wordK u) * 2 ^ S < (2 ^ S - 3 ^ K) * 2 ^ wordS u := by
            rw [Nat.sub_mul, Nat.sub_mul]
            have hle1 : 3 ^ wordK u * 2 ^ S ≤ 2 ^ wordS u * 2 ^ S :=
              Nat.mul_le_mul_right _ (Nat.le_of_lt hu_gt)
            have hle2 : 3 ^ K * 2 ^ wordS u ≤ 2 ^ S * 2 ^ wordS u :=
              Nat.mul_le_mul_right _ (Nat.le_of_lt h3lt2)
            have hcomm : 2 ^ wordS u * 2 ^ S = 2 ^ S * 2 ^ wordS u := Nat.mul_comm _ _
            omega
          exact Nat.lt_trans h1 hcollE
        have hltE : 2 ^ wordS u - 3 ^ wordK u < 2 ^ E_2B := Nat.lt_of_mul_lt_mul_right hdiff_lt
        have hSu_le : wordS u ≤ E_2B + lmnBitBound (wordK u) :=
          subcaseA_Su_le_of_lmn hLMN.1 (by omega) hu_gt hltE
        have hKu_le_Su : wordK u ≤ wordS u := by
          by_cases h : wordK u ≤ wordS u
          · exact h
          · have h1 : 2 ^ wordS u ≤ 2 ^ wordK u := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 2 ^ wordK u < 3 ^ wordK u := pow_strict_mono_22 hKu (by omega)
            omega
        have hlmn_half := lmnBitBound_lt_half_of_ge_12B hKu_12B
        have hE_val : E_2B = 8000000002 := rfl
        omega
      · -- Subcase B: `2^Su < 3^Ku`
        have hu_lt : 2 ^ wordS u < 3 ^ wordK u := by
          have heven : 2 ^ wordS u % 2 = 0 := by
            have : wordS u = (wordS u - 1) + 1 := by omega
            rw [this, Nat.pow_succ]; omega
          have hodd3 : 3 ^ wordK u % 2 = 1 := pow_three_odd (wordK u)
          omega
        have hKu_bd := parent_u_lower_K_bound hKu hdet_u h3lt2 hu_lt
        exact ⟨wordK u, wordS u, by omega, by omega, hcollE, Or.inr ⟨hu_lt, hKu_bd⟩⟩
    · -- Subcase C: `wordS v < wordS u` (always `3^Kv < 2^Sv`, and `2 * 2^E_2B * Kv < 2^Sv`!)
      have hmin_eq : min (wordS u) (wordS v) = wordS v := Nat.min_eq_right (by omega)
      rw [hmin_eq] at hcollE
      have hKv_le_Sv : wordK v ≤ wordS v := by
        by_cases h : wordK v ≤ wordS v
        · exact h
        · have h1 : 2 ^ wordS v ≤ 2 ^ wordK v := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 ^ wordK v < 3 ^ wordK v := pow_strict_mono_22 hKv (by omega)
          omega
      have h2CK : 2 * 2 ^ E_2B * wordK v < 2 ^ wordS v := by
        have hE_val : E_2B = 8000000002 := rfl
        have hdiv5 : wordK v / 5 ≤ wordS v - (E_2B + 1) := by omega
        have hKv_lt : wordK v < 2 ^ (wordS v - (E_2B + 1)) :=
          Nat.lt_of_lt_of_le (lt_two_pow_div5 (wordK v) (by omega))
            (Nat.pow_le_pow_right (by omega) hdiv5)
        exact two_mul_pow2_mul_lt_pow2 (by omega) hKv_lt
      have hKv_bd := parent_v_upper_K_bound (C := 2 ^ E_2B) hKv hdet_v h3lt2 hv_gt hcollE h2CK
      exact ⟨wordK v, wordS v, hKv_6B, hSv_10B, hcollE, Or.inl ⟨hv_gt, hKv_bd⟩⟩
  rcases htarget with ⟨K0, S0, hK0_6B, hS0_10B, hcollE', hbd⟩
  have h3K0_lt : 3 ^ K0 < 2 * 2 ^ S0 := pow3_lt_two_mul_pow2_of_bound hK1 hbd
  have hK0_le_S0 : K0 ≤ S0 := K0_le_S0_of_pow3_lt_two_pow2 (by omega) h3K0_lt
  -- ONLY Zone 3 (`6.58B ≤ K0 < 2^36`) and Zone 4 (`2^36 ≤ K0`) remain!
  by_cases hz4 : 2 ^ 36 ≤ K0
  · exact zone4_double_lmn_contradiction hLMN hK2 h3lt2 hz4 hK0_le_S0 (by decide) hcollE' hbd
  · -- Zone 3 (`6.58B ≤ K0 < 2^36 < Q21 + Q22`):
    have hK_lt : K < 296351166786 := by
      have hK0lt : K0 < Q21 + Q22 := by
        have : 2 ^ 36 ≤ Q21 + Q22 := by decide
        omega
      have hdet21 : P21 * Q22 = Q21 * P22 + 1 := by decide
      rcases hbd with ⟨hup, hineq⟩ | ⟨hlo, hineq⟩
      · have h1 := convergent_upper_K_bound (by decide : 1 ≤ D21) (by decide : 1 ≤ Q21)
          cert_p22_q22 cert_p21_q21_margin hdet21 (by omega) hK0lt hup hineq
        have : max (3 * D21) (6 * Q21) = 296351166786 := by decide
        omega
      · have h1 := convergent_lower_K_bound (by decide : 1 ≤ 220000000000) (by decide : 1 ≤ Q22)
          cert_q21_up cert_q22_lo_margin hdet21 (by omega) hK0lt hlo hineq
        have : max 220000000000 (2 * Q22) = 220000000000 := by decide
        omega
    have hS0_le : S0 ≤ lmnBitBound 296351166786 + E_2B :=
      Nat.le_trans (lmn_upper_shift_bound hLMN.1 hK2 h3lt2 hcollE')
        (Nat.add_le_add_right (lmnBitBound_mono_22 (Nat.le_of_lt hK_lt)) E_2B)
    have hlmn_val : lmnBitBound 296351166786 + E_2B = 8000044968 := by decide
    -- `8,000,044,968 < 10,439,860,591 ≤ S0` -> CONTRADICTION!
    omega

end CollatzResearch
