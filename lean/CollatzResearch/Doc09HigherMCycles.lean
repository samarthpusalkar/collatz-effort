import CollatzResearch.Basic
import CollatzResearch.Doc01Lattice
import CollatzResearch.Doc06LatticePhaseErgodicity
import CollatzResearch.Doc07DualLatticeCycles

/-!
# Monograph 9: Universal $m$-Cycle Exponential Height Bounds & Global Exclusions for $1 \le m \le 6$

Formal pure Lean 4 proofs (zero `sorry`, zero `native_decide`, zero custom axioms) of:
- **Theorem 9.1 (Universal Exponential Height Theorem for Arbitrary $m$-Cycles):**
  For EVERY $m \ge 1$, EVERY rational upper bound $3^p \le 2^q$ ($1 \le p \le q$), and EVERY
  valid positive $m$-phase chain starting at $t_0$:
  `2^(p^(m - 1) * K) ≤ (t_0 + 1)^(heightExp p q m)` where `heightExp p q m = ∑_{j=0}^{m-1} q^j p^{m-1-j}`.
  In particular, for $(p, q) = (1, 2)$, `2^K ≤ (t_0 + 1)^(2^m - 1)`; and for $(p, q) = (41, 65)$,
  `2^(41^(m - 1) * K) ≤ (t_0 + 1)^(heightExp 41 65 m)` (within 0.03% of the optimal `log_2(3)` exponent).
- **Theorem 9.2 (Exact $m$-Cycle Product Bound, Farey-Mediant Exclusion & Universal Fixed-$m$ Finiteness):**
  (a) Exact product bound `2^(K + L) * tMin^m < 3^K * (tMin + 1)^m`.
  (b) Pure-`Nat` Farey-Mediant Lemma + Master Convergent-Margin Exclusion Lemma via two-line Bernoulli bounds.
  (c) Universal Fixed-$m$ Finiteness Theorem: under `LMN1995_GeneralBound`, for EVERY $m \ge 1$
      there exists an explicit finite upper bound `KMax(m)` on all positive $m$-cycles.
- **Theorem 9.3 (Unconditional Pure-`Nat` Stopping-Time Verification $2 \le n \le 6000$):**
  Every integer $2 \le n \le 6000$ drops strictly below $n$ in $\le 81$ shortened steps, hence
  EVERY non-trivial Collatz cycle of ANY length $m \ge 1$ satisfies `6000 < tMin`.
- **Theorem 9.4 (Complete Global Non-Existence of ALL Non-Trivial $m$-Cycles for $1 \le m \le 6$):**
  (a) Unconditional pure-`Nat` exclusion of ALL non-trivial $m$-cycles ($1 \le m \le 6$) for
      ALL $1 \le K \le 301{,}738$ via a 3-zone cascading convergent certificate (`p7/q7`, `p9/q9`, `p13/q13`).
  (b) Global non-existence of ALL non-trivial $1$-, $2$-, $3$-, $4$-, $5$-, and $6$-cycles in $\mathbb{N}^+$
      under `LMN1995_GeneralBound` (unifying Steiner 1977, Simons 2005, and Simons–de Weger 2005).
-/

namespace CollatzResearch

private theorem pow_strict_mono' {a b m : Nat} (hm : 0 < m) (hab : a < b) : a ^ m < b ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hab
    | succ m' =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_lt (ih (by omega)) hab

/-! ## Section 1: Theorem 9.1 — Universal Exponential Height Theorem for Arbitrary $m$-Cycles -/

/-- Exact pure-`Nat` height exponent `D_m(p, q) = ∑_{j=0}^{m-1} q^j * p^(m - 1 - j)`. -/
def heightExp (p q : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => q * heightExp p q m + p ^ m

/-- Any non-empty lattice chain starts at a strictly positive integer `tStart ≥ 1`. -/
theorem isLatticeChain_start_pos {phases : List (Nat × Nat)} {tStart tEnd : Nat}
    (hne : phases ≠ []) (hchain : IsLatticeChain phases tStart tEnd) :
    1 ≤ tStart := by
  cases phases with
  | nil => exact absurd rfl hne
  | cons hd rest =>
    rcases hd with ⟨k, l⟩
    rcases hchain with ⟨y, _tNext, hk, _hl, ht, _hstep, _hrest⟩
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hval := latticeVal_add_one k y
    have hge : 2 ≤ 2 ^ k * (y + 1) := Nat.le_trans h2 (Nat.le_mul_of_pos_right _ (by omega))
    rw [ht]
    omega

/-- Single-phase height amplification: if `3^p ≤ 2^q` (`1 ≤ p ≤ q`) and `1 ≤ tNext`,
then `(tNext + 1)^p ≤ (tStart + 1)^q` (strictly `<`). -/
theorem lattice_phase_height_step {p q k l y tNext : Nat}
    (hp : 1 ≤ p) (hpq : p ≤ q) (h32 : 3 ^ p ≤ 2 ^ q)
    (hl : 1 ≤ l) (htNext : 1 ≤ tNext)
    (hstep : 2 ^ l * tNext = 3 ^ k * (y + 1) - 1) :
    (tNext + 1) ^ p < (latticeVal k y + 1) ^ q := by
  have h75 := theorem_7_5_lattice_phase_height hstep
  have h2k_le : 2 ^ k ≤ latticeVal k y + 1 := h75.1
  have h2kl_lt : 2 ^ (k + l) * tNext < 3 ^ k * (latticeVal k y + 1) := h75.2
  have h2l_ge2 : 2 ≤ 2 ^ l := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) hl
  have htNext_le : tNext + 1 ≤ 2 ^ l * tNext := by
    have : 2 * tNext ≤ 2 ^ l * tNext := Nat.mul_le_mul_right tNext h2l_ge2
    omega
  have hstep1 : 2 ^ k * (tNext + 1) < 3 ^ k * (latticeVal k y + 1) := by
    calc 2 ^ k * (tNext + 1)
        ≤ 2 ^ k * (2 ^ l * tNext) := Nat.mul_le_mul_left _ htNext_le
      _ = 2 ^ (k + l) * tNext := by rw [Nat.pow_add, Nat.mul_assoc]
      _ < 3 ^ k * (latticeVal k y + 1) := h2kl_lt
  have hpow : (2 ^ k * (tNext + 1)) ^ p < (3 ^ k * (latticeVal k y + 1)) ^ p :=
    pow_strict_mono' (by omega) hstep1
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have h3pk : (3 ^ k) ^ p ≤ (2 ^ q) ^ k := by
    rw [← Nat.pow_mul, Nat.mul_comm k p, Nat.pow_mul]
    exact Nat.pow_le_pow_left h32 k
  have hsplit : (2 ^ q) ^ k = (2 ^ k) ^ p * (2 ^ k) ^ (q - p) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    calc q * k = (p + (q - p)) * k := by congr 1; omega
      _ = p * k + (q - p) * k := Nat.add_mul p (q - p) k
      _ = k * p + k * (q - p) := by rw [Nat.mul_comm p k, Nat.mul_comm (q - p) k]
  have hlt2 : (2 ^ k) ^ p * (tNext + 1) ^ p < (2 ^ k) ^ p * ((2 ^ k) ^ (q - p) * (latticeVal k y + 1) ^ p) := by
    calc (2 ^ k) ^ p * (tNext + 1) ^ p
        < (3 ^ k) ^ p * (latticeVal k y + 1) ^ p := hpow
      _ ≤ (2 ^ q) ^ k * (latticeVal k y + 1) ^ p := Nat.mul_le_mul_right _ h3pk
      _ = (2 ^ k) ^ p * ((2 ^ k) ^ (q - p) * (latticeVal k y + 1) ^ p) := by
            rw [hsplit, Nat.mul_assoc]
  have hcancel : (tNext + 1) ^ p < (2 ^ k) ^ (q - p) * (latticeVal k y + 1) ^ p :=
    Nat.lt_of_mul_lt_mul_left hlt2
  have hle_rhs : (2 ^ k) ^ (q - p) * (latticeVal k y + 1) ^ p ≤ (latticeVal k y + 1) ^ q := by
    calc (2 ^ k) ^ (q - p) * (latticeVal k y + 1) ^ p
        ≤ (latticeVal k y + 1) ^ (q - p) * (latticeVal k y + 1) ^ p :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2k_le (q - p))
      _ = (latticeVal k y + 1) ^ ((q - p) + p) := (Nat.pow_add _ _ _).symm
      _ = (latticeVal k y + 1) ^ q := by congr 1; omega
  exact Nat.lt_of_lt_of_le hcancel hle_rhs

/-- **Theorem 9.1 (Universal Exponential Height Theorem for Arbitrary $m$-Cycles):**
For ANY $p, q$ with $1 \le p \le q$ and $3^p \le 2^q$, and ANY non-empty lattice chain
`IsLatticeChain phases tStart tEnd` of length `m = phases.length ≥ 1` and total odd steps `K = sumK phases`:
`2^(p^(m - 1) * K) ≤ (tStart + 1)^(heightExp p q m)`. -/
theorem theorem_9_1_universal_m_cycle_height {p q : Nat}
    (hp : 1 ≤ p) (hpq : p ≤ q) (h32 : 3 ^ p ≤ 2 ^ q)
    (phases : List (Nat × Nat)) (tStart tEnd : Nat)
    (hne : phases ≠ [])
    (hchain : IsLatticeChain phases tStart tEnd) :
    2 ^ (p ^ (phases.length - 1) * sumK phases) ≤
    (tStart + 1) ^ heightExp p q phases.length := by
  induction phases generalizing tStart with
  | nil => exact absurd rfl hne
  | cons hd rest ih =>
    rcases hd with ⟨k, l⟩
    rcases hchain with ⟨y, tNext, _hk, hl, ht, hstep, hrest⟩
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.pow_zero,
        Nat.one_mul, sumK, Nat.add_zero, heightExp, Nat.mul_zero, Nat.zero_add, Nat.pow_one]
      rw [ht]
      exact (theorem_7_5_lattice_phase_height hstep).1
    | cons hd2 rest2 =>
      let m := (hd2 :: rest2).length
      have hm_pos : 1 ≤ m := by simp [m]
      have hih := ih tNext (by simp) hrest
      have htNext_pos : 1 ≤ tNext := isLatticeChain_start_pos (by simp) hrest
      have hamp : (tNext + 1) ^ p < (latticeVal k y + 1) ^ q :=
        lattice_phase_height_step hp hpq h32 hl htNext_pos hstep
      have h2k : 2 ^ k ≤ latticeVal k y + 1 := (theorem_7_5_lattice_phase_height hstep).1
      -- Part 1: 2^(p^m * k) ≤ (tStart + 1)^(p^m)
      have hpart1 : 2 ^ (p ^ m * k) ≤ (tStart + 1) ^ (p ^ m) := by
        rw [ht, Nat.mul_comm (p ^ m) k, Nat.pow_mul]
        exact Nat.pow_le_pow_left h2k (p ^ m)
      -- Part 2: 2^(p^m * sumK (hd2 :: rest2)) ≤ (tStart + 1)^(q * heightExp p q m)
      have hpm : p ^ m = p ^ (m - 1) * p := by
        have : m = (m - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ]
      have hpart2 : 2 ^ (p ^ m * sumK (hd2 :: rest2)) ≤
          (tStart + 1) ^ (q * heightExp p q m) := by
        have hpow_ih : (2 ^ (p ^ (m - 1) * sumK (hd2 :: rest2))) ^ p ≤
            ((tNext + 1) ^ heightExp p q m) ^ p :=
          Nat.pow_le_pow_left hih p
        have hlhs : (2 ^ (p ^ (m - 1) * sumK (hd2 :: rest2))) ^ p =
            2 ^ (p ^ m * sumK (hd2 :: rest2)) := by
          rw [← Nat.pow_mul, hpm, Nat.mul_right_comm]
        have hrhs : ((tNext + 1) ^ heightExp p q m) ^ p ≤
            (tStart + 1) ^ (q * heightExp p q m) := by
          rw [← Nat.pow_mul, Nat.mul_comm (heightExp p q m) p, Nat.pow_mul, ht]
          calc ((tNext + 1) ^ p) ^ heightExp p q m
              ≤ ((latticeVal k y + 1) ^ q) ^ heightExp p q m :=
                  Nat.pow_le_pow_left (Nat.le_of_lt hamp) _
            _ = (latticeVal k y + 1) ^ (q * heightExp p q m) := (Nat.pow_mul _ _ _).symm
        rw [hlhs] at hpow_ih
        exact Nat.le_trans hpow_ih hrhs
      -- Combine Part 1 and Part 2
      have hlen : ((k, l) :: hd2 :: rest2).length = m + 1 := rfl
      have hlen_sub : ((k, l) :: hd2 :: rest2).length - 1 = m := by omega
      rw [hlen_sub, hlen]
      show 2 ^ (p ^ m * (k + sumK (hd2 :: rest2))) ≤
        (tStart + 1) ^ (q * heightExp p q m + p ^ m)
      rw [Nat.mul_add, Nat.pow_add, Nat.pow_add, Nat.mul_comm ((tStart + 1) ^ (q * heightExp p q m))]
      exact Nat.mul_le_mul hpart1 hpart2

/-- Specialization `(p, q) = (1, 2)`: `heightExp 1 2 m = 2^m - 1`. -/
theorem heightExp_one_two (m : Nat) : heightExp 1 2 m = 2 ^ m - 1 := by
  induction m with
  | zero => simp [heightExp]
  | succ m ih =>
    unfold heightExp
    rw [ih, Nat.one_pow, Nat.pow_succ]
    have hpos := Nat.two_pow_pos m
    omega

/-- Specialization `(p, q) = (1, 2)` of Theorem 9.1:
`2^K ≤ (tStart + 1)^(2^m - 1)` for EVERY valid $m$-phase chain! -/
theorem theorem_9_1_height_simple (phases : List (Nat × Nat)) (tStart tEnd : Nat)
    (hne : phases ≠ []) (hchain : IsLatticeChain phases tStart tEnd) :
    2 ^ sumK phases ≤ (tStart + 1) ^ (2 ^ phases.length - 1) := by
  have h := theorem_9_1_universal_m_cycle_height (p := 1) (q := 2)
    (by decide) (by decide) (by decide) phases tStart tEnd hne hchain
  rw [Nat.one_pow, Nat.one_mul, heightExp_one_two] at h
  exact h

/-- Sharp rational upper bound `3^41 ≤ 2^65` (`65/41 ≈ 1.58537` vs `log_2(3) ≈ 1.58496`). -/
theorem pow_three_41_le_pow_two_65 : 3 ^ 41 ≤ 2 ^ 65 := by decide

/-- Specialization `(p, q) = (41, 65)` of Theorem 9.1 (within 0.03% of optimal `log_2 3`!). -/
theorem theorem_9_1_height_sharp41 (phases : List (Nat × Nat)) (tStart tEnd : Nat)
    (hne : phases ≠ []) (hchain : IsLatticeChain phases tStart tEnd) :
    2 ^ (41 ^ (phases.length - 1) * sumK phases) ≤
    (tStart + 1) ^ heightExp 41 65 phases.length :=
  theorem_9_1_universal_m_cycle_height (p := 41) (q := 65)
    (by decide) (by decide) pow_three_41_le_pow_two_65 phases tStart tEnd hne hchain

/-! ## Section 2: Theorem 9.2 — Exact $m$-Cycle Product Bound, Farey-Mediant Exclusion & Fixed-$m$ Finiteness -/

/-- A lattice chain whose every visited local minimum is at least `tMin`. -/
def IsLatticeChainMin : List (Nat × Nat) → Nat → Nat → Nat → Prop
  | [], tStart, tEnd, _tMin => tStart = tEnd
  | (k, l) :: rest, tStart, tEnd, tMin =>
    tMin ≤ tStart ∧
    ∃ y tNext,
      1 ≤ k ∧ 1 ≤ l ∧
      tStart = latticeVal k y ∧
      2 ^ l * tNext = 3 ^ k * (y + 1) - 1 ∧
      IsLatticeChainMin rest tNext tEnd tMin

/-- Every `IsLatticeChainMin` forgets its lower-bound witness to yield an `IsLatticeChain`. -/
theorem isLatticeChainMin_to_chain {phases : List (Nat × Nat)} {tStart tEnd tMin : Nat}
    (h : IsLatticeChainMin phases tStart tEnd tMin) :
    IsLatticeChain phases tStart tEnd := by
  induction phases generalizing tStart with
  | nil => exact h
  | cons hd rest ih =>
    rcases hd with ⟨k, l⟩
    rcases h with ⟨_hge, y, tNext, hk, hl, ht, hstep, hrest⟩
    exact ⟨y, tNext, hk, hl, ht, hstep, ih hrest⟩

/-- Inductively chained multiplicative product bound along `IsLatticeChainMin`. -/
theorem chain_product_bound_aux {phases : List (Nat × Nat)} {tStart tEnd tMin : Nat}
    (htMin : 1 ≤ tMin) (hchain : IsLatticeChainMin phases tStart tEnd tMin) :
    2 ^ (sumK phases + sumL phases) * tEnd * tMin ^ phases.length ≤
    3 ^ sumK phases * tStart * (tMin + 1) ^ phases.length ∧
    (phases ≠ [] →
      2 ^ (sumK phases + sumL phases) * tEnd * tMin ^ phases.length <
      3 ^ sumK phases * tStart * (tMin + 1) ^ phases.length) := by
  induction phases generalizing tStart with
  | nil =>
    unfold IsLatticeChainMin at hchain
    subst hchain
    refine ⟨by simp [sumK, sumL], fun h => absurd rfl h⟩
  | cons hd rest ih =>
    rcases hd with ⟨k, l⟩
    rcases hchain with ⟨hge, y, tNext, _hk, _hl, ht, hstep, hrest⟩
    have hih := (ih hrest).1
    have h75 := (theorem_7_5_lattice_phase_height hstep).2
    rw [← ht] at h75
    -- Single-step strict bound: 2^(k+l) * tNext * tMin < 3^k * tStart * (tMin + 1)
    have hmul_min : (tStart + 1) * tMin ≤ tStart * (tMin + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hone : 2 ^ (k + l) * tNext * tMin < 3 ^ k * tStart * (tMin + 1) := by
      calc 2 ^ (k + l) * tNext * tMin
          < 3 ^ k * (tStart + 1) * tMin := Nat.mul_lt_mul_of_pos_right h75 (by omega)
        _ = 3 ^ k * ((tStart + 1) * tMin) := Nat.mul_assoc _ _ _
        _ ≤ 3 ^ k * (tStart * (tMin + 1)) := Nat.mul_le_mul_left _ hmul_min
        _ = 3 ^ k * tStart * (tMin + 1) := (Nat.mul_assoc _ _ _).symm
    -- Combine with IH: note tNext > 0 (since tEnd > 0 or rest has a step; wait: prove 1 ≤ tNext!)
    -- Actually even simpler: multiply hih by 2^(k+l) * tMin and hone by 3^(sumK rest) * (tMin+1)^rest.length!
    have hlt_combined :
        2 ^ (sumK ((k, l) :: rest) + sumL ((k, l) :: rest)) * tEnd *
          tMin ^ ((k, l) :: rest).length <
        3 ^ sumK ((k, l) :: rest) * tStart * (tMin + 1) ^ ((k, l) :: rest).length := by
      -- Express LHS = (2^(k+l) * tMin) * (2^(sumK rest + sumL rest) * tEnd * tMin^rest.length)
      have hlhs_eq :
          2 ^ (sumK ((k, l) :: rest) + sumL ((k, l) :: rest)) * tEnd *
            tMin ^ ((k, l) :: rest).length =
          (2 ^ (k + l) * tMin) *
            (2 ^ (sumK rest + sumL rest) * tEnd * tMin ^ rest.length) := by
        simp only [sumK, sumL, List.length_cons]
        have hexp : k + sumK rest + (l + sumL rest) = (k + l) + (sumK rest + sumL rest) := by omega
        rw [hexp, Nat.pow_add, Nat.pow_succ]
        ac_rfl
      have hmid_eq :
          (2 ^ (k + l) * tMin) *
            (3 ^ sumK rest * tNext * (tMin + 1) ^ rest.length) =
          (2 ^ (k + l) * tNext * tMin) *
            (3 ^ sumK rest * (tMin + 1) ^ rest.length) := by
        ac_rfl
      have hrhs_eq :
          (3 ^ k * tStart * (tMin + 1)) *
            (3 ^ sumK rest * (tMin + 1) ^ rest.length) =
          3 ^ sumK ((k, l) :: rest) * tStart * (tMin + 1) ^ ((k, l) :: rest).length := by
        simp only [sumK, List.length_cons]
        rw [Nat.pow_add, Nat.pow_succ]
        ac_rfl
      have hpos_fac : 0 < 3 ^ sumK rest * (tMin + 1) ^ rest.length :=
        Nat.mul_pos (pow_three_pos _) (Nat.pow_pos (by omega))
      calc 2 ^ (sumK ((k, l) :: rest) + sumL ((k, l) :: rest)) * tEnd *
              tMin ^ ((k, l) :: rest).length
          = (2 ^ (k + l) * tMin) *
              (2 ^ (sumK rest + sumL rest) * tEnd * tMin ^ rest.length) := hlhs_eq
        _ ≤ (2 ^ (k + l) * tMin) *
              (3 ^ sumK rest * tNext * (tMin + 1) ^ rest.length) :=
            Nat.mul_le_mul_left _ hih
        _ = (2 ^ (k + l) * tNext * tMin) *
              (3 ^ sumK rest * (tMin + 1) ^ rest.length) := hmid_eq
        _ < (3 ^ k * tStart * (tMin + 1)) *
              (3 ^ sumK rest * (tMin + 1) ^ rest.length) :=
            Nat.mul_lt_mul_of_pos_right hone hpos_fac
        _ = 3 ^ sumK ((k, l) :: rest) * tStart * (tMin + 1) ^ ((k, l) :: rest).length := hrhs_eq
    exact ⟨Nat.le_of_lt hlt_combined, fun _ => hlt_combined⟩

/-- **Theorem 9.2(a) (Exact $m$-Cycle Product Upper Bound):**
For ANY non-empty closed $m$-cycle `IsLatticeChainMin phases t0 t0 tMin` with `1 ≤ tMin`:
1. `3^K < 2^(K + L)`, and
2. `2^(K + L) * tMin^m < 3^K * (tMin + 1)^m`. -/
theorem theorem_9_2_m_cycle_product_bound {phases : List (Nat × Nat)} {t0 tMin : Nat}
    (hne : phases ≠ []) (htMin : 1 ≤ tMin)
    (hcyc : IsLatticeChainMin phases t0 t0 tMin) :
    3 ^ sumK phases < 2 ^ (sumK phases + sumL phases) ∧
    2 ^ (sumK phases + sumL phases) * tMin ^ phases.length <
    3 ^ sumK phases * (tMin + 1) ^ phases.length := by
  have hchain := isLatticeChainMin_to_chain hcyc
  have ht0_pos : 1 ≤ t0 := isLatticeChain_start_pos hne hchain
  -- 3^K < 2^(K + L) from Theorem 7.1
  have hlt32 : 3 ^ sumK phases < 2 ^ (sumK phases + sumL phases) := by
    cases phases with
    | nil => exact absurd rfl hne
    | cons hd rest =>
      rcases hd with ⟨k0, l0⟩
      rcases hchain with ⟨y0, tNext, hk0, hl0, ht0, hstep, hrest⟩
      have hcyc' : IsLatticeChain ((k0, l0) :: rest) (latticeVal k0 y0) (latticeVal k0 y0) := by
        rw [← ht0]; exact ⟨y0, tNext, hk0, hl0, ht0, hstep, hrest⟩
      exact (theorem_7_1_dual_lattice_m_cycle k0 l0 rest y0 hcyc').1
  -- Product bound from chain_product_bound_aux, canceling t0 ≥ 1
  have hprod := (chain_product_bound_aux htMin hcyc).2 hne
  have hcancel :
      t0 * (2 ^ (sumK phases + sumL phases) * tMin ^ phases.length) <
      t0 * (3 ^ sumK phases * (tMin + 1) ^ phases.length) := by
    have h1 : t0 * (2 ^ (sumK phases + sumL phases) * tMin ^ phases.length) =
        2 ^ (sumK phases + sumL phases) * t0 * tMin ^ phases.length := by ac_rfl
    have h2 : t0 * (3 ^ sumK phases * (tMin + 1) ^ phases.length) =
        3 ^ sumK phases * t0 * (tMin + 1) ^ phases.length := by ac_rfl
    rw [h1, h2]
    exact hprod
  exact ⟨hlt32, Nat.lt_of_mul_lt_mul_left hcancel⟩

/-- **Theorem 9.2(b) (Pure-`Nat` Farey-Mediant Convergent Gap Lemma):**
If `2^pLo < 3^qLo` (lower semi-convergent) and `pUp * qLo = pLo * qUp + 1` (determinant `+1`),
then for EVERY `1 ≤ K < qLo + qUp` and EVERY `S` with `3^K < 2^S`:
`K * pUp ≤ S * qUp`! -/
theorem theorem_9_2_farey_mediant_gap {pUp qUp pLo qLo K S : Nat}
    (hlo : 2 ^ pLo < 3 ^ qLo)
    (hdet : pUp * qLo = pLo * qUp + 1)
    (hK_pos : 1 ≤ K) (hK_lt : K < qLo + qUp)
    (hlt : 3 ^ K < 2 ^ S) :
    K * pUp ≤ S * qUp := by
  have hqLo_pos : 0 < qLo := by
    by_cases h0 : qLo = 0
    · subst h0; simp at hlo
    · omega
  -- Step 1: 2^(pLo * K) < 3^(qLo * K) < 2^(qLo * S) => pLo * K < qLo * S
  have hpow : 2 ^ (pLo * K) < 2 ^ (qLo * S) := by
    calc 2 ^ (pLo * K) = (2 ^ pLo) ^ K := Nat.pow_mul 2 pLo K
      _ < (3 ^ qLo) ^ K := pow_strict_mono' (by omega) hlo
      _ = (3 ^ K) ^ qLo := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      _ < (2 ^ S) ^ qLo := pow_strict_mono' hqLo_pos hlt
      _ = 2 ^ (qLo * S) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hlin_lo : pLo * K + 1 ≤ qLo * S := by
    by_cases hle : qLo * S ≤ pLo * K
    · have := Nat.pow_le_pow_right (n := 2) (by omega) hle; omega
    · omega
  -- Step 2: Suppose S * qUp < K * pUp => S * qUp + 1 ≤ K * pUp; cross-multiply for contradiction!
  by_cases hok : K * pUp ≤ S * qUp
  · exact hok
  · exfalso
    have hlin_up : S * qUp + 1 ≤ K * pUp := by omega
    have h1 : qUp * (pLo * K + 1) ≤ qUp * (qLo * S) := Nat.mul_le_mul_left qUp hlin_lo
    have h2 : qLo * (S * qUp + 1) ≤ qLo * (K * pUp) := Nat.mul_le_mul_left qLo hlin_up
    have hmul_eq : qUp * (qLo * S) = qLo * (S * qUp) := by ac_rfl
    have hdetK : qLo * (K * pUp) = qUp * (pLo * K) + K := by
      calc qLo * (K * pUp) = K * (pUp * qLo) := by ac_rfl
        _ = K * (pLo * qUp + 1) := by rw [hdet]
        _ = K * (pLo * qUp) + K := by rw [Nat.mul_add, Nat.mul_one]
        _ = qUp * (pLo * K) + K := by ac_rfl
    rw [Nat.mul_add, Nat.mul_one] at h1 h2
    omega

/-- Two-line pure-`Nat` generalized upper Bernoulli bound:
for `n ≤ M`, `(M + 1)^n * (M - n) ≤ M^(n + 1)`. -/
theorem nat_bernoulli_upper {M n : Nat} (hn : n ≤ M) :
    (M + 1) ^ n * (M - n) ≤ M ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (M + 1) * (M - (n + 1)) ≤ M * (M - n) := by
      have h1 : (M + 1) * (M - (n + 1)) = M * (M - (n + 1)) + (M - (n + 1)) := by
        rw [Nat.add_mul, Nat.one_mul]
      have h2 : M * (M - n) = M * (M - (n + 1)) + M := by
        have : M - n = (M - (n + 1)) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one]
      omega
    calc (M + 1) ^ (n + 1) * (M - (n + 1))
        = (M + 1) ^ n * ((M + 1) * (M - (n + 1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (M + 1) ^ n * (M * (M - n)) := Nat.mul_le_mul_left _ hstep
      _ = M * ((M + 1) ^ n * (M - n)) := by ac_rfl
      _ ≤ M * M ^ (n + 1) := Nat.mul_le_mul_left M (ih (by omega))
      _ = M ^ (n + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]

/-- Two-line pure-`Nat` lower Bernoulli bound:
for `K ≥ 1`, `(D + K) * D^(K - 1) ≤ (D + 1)^K`. -/
theorem nat_bernoulli_lower (D K : Nat) (hK : 1 ≤ K) :
    (D + K) * D ^ (K - 1) ≤ (D + 1) ^ K := by
  induction K with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hih := ih (by omega)
      have hsub : k + 1 + 1 - 1 = k + 1 := by omega
      have hsub' : k + 1 - 1 = k := by omega
      rw [hsub]
      rw [hsub'] at hih
      have hstep : (D + (k + 2)) * D ^ (k + 1) ≤ (D + (k + 1)) * D ^ k * (D + 1) := by
        have h1 : (D + (k + 1)) * D ^ k * (D + 1) =
            (D + (k + 1)) * D ^ (k + 1) + (D + (k + 1)) * D ^ k := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, ← Nat.pow_succ]
        have h2 : (D + (k + 2)) * D ^ (k + 1) =
            (D + (k + 1)) * D ^ (k + 1) + D ^ (k + 1) := by
          have : D + (k + 2) = (D + (k + 1)) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        have h3 : D ^ (k + 1) ≤ (D + (k + 1)) * D ^ k := by
          rw [Nat.pow_succ, Nat.mul_comm]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
      calc (D + (k + 2)) * D ^ (k + 1)
          ≤ (D + (k + 1)) * D ^ k * (D + 1) := hstep
        _ ≤ (D + 1) ^ (k + 1) * (D + 1) := Nat.mul_le_mul_right _ hih
        _ = (D + 1) ^ (k + 2) := (Nat.pow_succ _ _).symm

/-- **Master Convergent-Margin Exclusion Lemma (Pure `Nat`, Zero Reals):**
Given an upper convergent `(pUp, qUp)` with margin `(D + 1) * 3^qUp < D * 2^pUp` and a lower
semi-convergent `(pLo, qLo)` with `2^pLo < 3^qLo` and determinant `pUp * qLo = pLo * qUp + 1`,
NO tuple `(m, K, S, tMin)` can simultaneously satisfy:
- `1 ≤ D`, `1 ≤ tMin`, `1 ≤ K < qLo + qUp`, `3^K < 2^S`,
- `2^S * tMin^m < 3^K * (tMin + 1)^m`, and
- `m * qUp * (D + K) ≤ K * tMin`. -/
theorem theorem_9_2_convergent_margin_exclusion {pUp qUp pLo qLo D m K S tMin : Nat}
    (hD : 1 ≤ D) (htMin : 1 ≤ tMin) (hqUp : 1 ≤ qUp)
    (hlo : 2 ^ pLo < 3 ^ qLo)
    (hmargin : (D + 1) * 3 ^ qUp < D * 2 ^ pUp)
    (hdet : pUp * qLo = pLo * qUp + 1)
    (hK_pos : 1 ≤ K) (hK_lt : K < qLo + qUp)
    (hlt : 3 ^ K < 2 ^ S)
    (hprod : 2 ^ S * tMin ^ m < 3 ^ K * (tMin + 1) ^ m)
    (hcond : m * qUp * (D + K) ≤ K * tMin) :
    False := by
  -- 1. Farey-Mediant gives K * pUp ≤ S * qUp
  have hfarey : K * pUp ≤ S * qUp :=
    theorem_9_2_farey_mediant_gap hlo hdet hK_pos hK_lt hlt
  -- 2. From hmargin^K and hfarey: (D + 1)^K * 3^(K * qUp) < D^K * 2^(S * qUp)
  have hpow_m : ((D + 1) * 3 ^ qUp) ^ K < (D * 2 ^ pUp) ^ K :=
    pow_strict_mono' (by omega) hmargin
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm qUp K, Nat.mul_comm pUp K] at hpow_m
  have hgap : (D + 1) ^ K * 3 ^ (K * qUp) < D ^ K * 2 ^ (S * qUp) := by
    calc (D + 1) ^ K * 3 ^ (K * qUp)
        < D ^ K * 2 ^ (K * pUp) := hpow_m
      _ ≤ D ^ K * 2 ^ (S * qUp) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hfarey)
  -- 3. Raise hprod to power qUp: 2^(S * qUp) * tMin^(m * qUp) < 3^(K * qUp) * (tMin + 1)^(m * qUp)
  have hprod_q : 2 ^ (S * qUp) * tMin ^ (m * qUp) < 3 ^ (K * qUp) * (tMin + 1) ^ (m * qUp) := by
    have hp := pow_strict_mono' (by omega : 0 < qUp) hprod
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hp
    exact hp
  -- 4. Combine (2) and (3) to cancel 3^(K * qUp) and 2^(S * qUp):
  have hcomb : (D + 1) ^ K * tMin ^ (m * qUp) < D ^ K * (tMin + 1) ^ (m * qUp) := by
    have hpos_t : 0 < tMin ^ (m * qUp) := Nat.pow_pos (by omega)
    have hpos_D : 0 < D ^ K := Nat.pow_pos (by omega)
    have hbig :
        (2 ^ (S * qUp) * 3 ^ (K * qUp)) * ((D + 1) ^ K * tMin ^ (m * qUp)) <
        (2 ^ (S * qUp) * 3 ^ (K * qUp)) * (D ^ K * (tMin + 1) ^ (m * qUp)) := by
      have h1 : (2 ^ (S * qUp) * 3 ^ (K * qUp)) * ((D + 1) ^ K * tMin ^ (m * qUp)) =
          ((D + 1) ^ K * 3 ^ (K * qUp)) * (2 ^ (S * qUp) * tMin ^ (m * qUp)) := by ac_rfl
      have h2 : (D ^ K * 2 ^ (S * qUp)) * (2 ^ (S * qUp) * tMin ^ (m * qUp)) <
          (D ^ K * 2 ^ (S * qUp)) * (3 ^ (K * qUp) * (tMin + 1) ^ (m * qUp)) :=
        Nat.mul_lt_mul_of_pos_left hprod_q (Nat.mul_pos hpos_D (Nat.two_pow_pos _))
      have h3 : (D ^ K * 2 ^ (S * qUp)) * (3 ^ (K * qUp) * (tMin + 1) ^ (m * qUp)) =
          (2 ^ (S * qUp) * 3 ^ (K * qUp)) * (D ^ K * (tMin + 1) ^ (m * qUp)) := by ac_rfl
      rw [h1]
      calc ((D + 1) ^ K * 3 ^ (K * qUp)) * (2 ^ (S * qUp) * tMin ^ (m * qUp))
          < (D ^ K * 2 ^ (S * qUp)) * (2 ^ (S * qUp) * tMin ^ (m * qUp)) :=
            Nat.mul_lt_mul_of_pos_right hgap (Nat.mul_pos (Nat.two_pow_pos _) hpos_t)
        _ < (D ^ K * 2 ^ (S * qUp)) * (3 ^ (K * qUp) * (tMin + 1) ^ (m * qUp)) := h2
        _ = (2 ^ (S * qUp) * 3 ^ (K * qUp)) * (D ^ K * (tMin + 1) ^ (m * qUp)) := h3
    exact Nat.lt_of_mul_lt_mul_left hbig
  -- 5. Apply upper & lower Bernoulli bounds!
  let n := m * qUp
  have hn_lt : n < tMin := by
    have hmul : n * K < K * tMin := by
      have : n * D + n * K ≤ K * tMin := by rw [← Nat.mul_add]; exact hcond
      have hpos_n : 0 < n * D ∨ n = 0 := by
        by_cases h0 : n = 0
        · right; exact h0
        · left; exact Nat.mul_pos (by omega) (by omega)
      rcases hpos_n with hp | h0
      · omega
      · rw [h0, Nat.zero_mul]; exact Nat.mul_pos (by omega) (by omega)
    rw [Nat.mul_comm n K] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hD_tMin : D * tMin ≤ (D + K) * (tMin - n) := by
    have hexp1 : n * D + n * K ≤ K * tMin := by rw [← Nat.mul_add]; exact hcond
    have hsub_eq : (D + K) * (tMin - n) + (D + K) * n = (D + K) * tMin := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hn_lt)]
    have h1 : (D + K) * n = n * D + n * K := by rw [Nat.add_mul, Nat.mul_comm D n, Nat.mul_comm K n]
    have h2 : (D + K) * tMin = D * tMin + K * tMin := Nat.add_mul D K tMin
    omega
  have hub := nat_bernoulli_upper (M := tMin) (n := n) (Nat.le_of_lt hn_lt)
  have hlb := nat_bernoulli_lower D K hK_pos
  have hDK : D ^ K = D * D ^ (K - 1) := by
    have : K = (K - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have hfinal : (D + K) * D ^ (K - 1) * (tMin - n) * tMin ^ n <
      (D * tMin) * D ^ (K - 1) * tMin ^ n := by
    calc (D + K) * D ^ (K - 1) * (tMin - n) * tMin ^ n
        ≤ (D + 1) ^ K * (tMin - n) * tMin ^ n :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlb)
      _ = (tMin - n) * ((D + 1) ^ K * tMin ^ n) := by ac_rfl
      _ < (tMin - n) * (D ^ K * (tMin + 1) ^ n) :=
          Nat.mul_lt_mul_of_pos_left hcomb (by omega)
      _ = D ^ K * ((tMin + 1) ^ n * (tMin - n)) := by ac_rfl
      _ ≤ D ^ K * tMin ^ (n + 1) := Nat.mul_le_mul_left _ hub
      _ = (D * D ^ (K - 1)) * (tMin * tMin ^ n) := by rw [hDK, Nat.pow_succ, Nat.mul_comm (tMin ^ n)]
      _ = (D * tMin) * D ^ (K - 1) * tMin ^ n := by ac_rfl
  have hfinal2 : (D * tMin) * (D ^ (K - 1) * tMin ^ n) ≤
      ((D + K) * (tMin - n)) * (D ^ (K - 1) * tMin ^ n) :=
    Nat.mul_le_mul_right _ hD_tMin
  have hrearr : (D + K) * D ^ (K - 1) * (tMin - n) * tMin ^ n =
      ((D + K) * (tMin - n)) * (D ^ (K - 1) * tMin ^ n) := by ac_rfl
  have hrearr2 : (D * tMin) * D ^ (K - 1) * tMin ^ n =
      (D * tMin) * (D ^ (K - 1) * tMin ^ n) := by ac_rfl
  omega

/-- Pure-`Nat` Laurent–Mignotte–Nesterenko (1995) Corollary 2 bit-bound:
for every `K ≥ 2` and `3^K < 2^S`, LMN (1995) implies
`S ln 2 - K ln 3 > 2^(-lmnBitBound K)`, i.e., `3^K ≤ (2^S - 3^K) * 2^(lmnBitBound K)`.
(Strictly implied by LMN 1995 Corollary 2 since `24.34 * ln 3 < 107 / 4` and `ln(b') + 0.14 < log2 K + 3`.) -/
def lmnBitBound (K : Nat) : Nat :=
  let h := max (Nat.log2 K + 3) 21
  (107 * h * h) / 4

/-- Explicit hypothesis proposition for LMN (1995) Corollary 2 (never declared as an `axiom`!). -/
def LMN1995_GeneralBound : Prop :=
  ∀ K S : Nat, 2 ≤ K → 3 ^ K < 2 ^ S → 3 ^ K ≤ (2 ^ S - 3 ^ K) * 2 ^ lmnBitBound K

/-- Core LMN contradiction helper: if `2^(lmnBitBound K + m_bits) ≤ tMin + 1` with `m + 1 ≤ tMin`
and `m * 2^L + m < 2^(L + m_bits)`, then `LMN1995_GeneralBound` contradicts the $m$-cycle product bound! -/
theorem lmn_cycle_contradiction {m K S tMin : Nat}
    (hLMN : LMN1995_GeneralBound)
    (_hm : 1 ≤ m) (hK2 : 2 ≤ K) (hlt : 3 ^ K < 2 ^ S)
    (htMin : m + 1 ≤ tMin)
    (hprod : 2 ^ S * tMin ^ m < 3 ^ K * (tMin + 1) ^ m)
    (hbig : m * 2 ^ lmnBitBound K + m < tMin + 1) :
    False := by
  have hub := nat_bernoulli_upper (M := tMin) (n := m) (by omega)
  -- 2^S * tMin^m * (tMin - m) < 3^K * (tMin + 1)^m * (tMin - m) ≤ 3^K * tMin^(m + 1)
  have h1 : 2 ^ S * (tMin - m) < 3 ^ K * tMin := by
    have hmul : tMin ^ m * (2 ^ S * (tMin - m)) < tMin ^ m * (3 ^ K * tMin) := by
      have hl : tMin ^ m * (2 ^ S * (tMin - m)) = (2 ^ S * tMin ^ m) * (tMin - m) := by ac_rfl
      have hr : tMin ^ m * (3 ^ K * tMin) = 3 ^ K * tMin ^ (m + 1) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [hl, hr]
      calc (2 ^ S * tMin ^ m) * (tMin - m)
          < (3 ^ K * (tMin + 1) ^ m) * (tMin - m) := Nat.mul_lt_mul_of_pos_right hprod (by omega)
        _ = 3 ^ K * ((tMin + 1) ^ m * (tMin - m)) := Nat.mul_assoc _ _ _
        _ ≤ 3 ^ K * tMin ^ (m + 1) := Nat.mul_le_mul_left _ hub
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- (2^S - 3^K) * (tMin - m) < 3^K * m
  have h2 : (2 ^ S - 3 ^ K) * (tMin - m) < 3 ^ K * m := by
    have hsub : 3 ^ K * (tMin - m) + 3 ^ K * m = 3 ^ K * tMin := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hle_mul : 3 ^ K * (tMin - m) ≤ 2 ^ S * (tMin - m) :=
      Nat.mul_le_mul_right (tMin - m) (Nat.le_of_lt hlt)
    rw [Nat.sub_mul]
    omega
  have hlmn := hLMN K S hK2 hlt
  have h3 : (2 ^ S - 3 ^ K) * (tMin - m) < (2 ^ S - 3 ^ K) * (m * 2 ^ lmnBitBound K) := by
    calc (2 ^ S - 3 ^ K) * (tMin - m)
        < 3 ^ K * m := h2
      _ ≤ (2 ^ S - 3 ^ K) * 2 ^ lmnBitBound K * m := Nat.mul_le_mul_right m hlmn
      _ = (2 ^ S - 3 ^ K) * (m * 2 ^ lmnBitBound K) := by ac_rfl
  have h4 : tMin - m < m * 2 ^ lmnBitBound K := Nat.lt_of_mul_lt_mul_left h3
  omega

/-- Helper: `2 ^ Nat.log2 n ≤ n` for `n ≥ 1`. -/
theorem two_pow_log2_le {n : Nat} (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n := by
  exact Nat.log2_self_le (by omega)

/-- Helper: `9 * (k + 2)^2 ≤ 4^k` for all `k ≥ 5`. -/
theorem nine_mul_sq_le_four_pow {k : Nat} (hk : 5 ≤ k) : 9 * (k + 2) ^ 2 ≤ 4 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hbase : k < 5
    · have hk5 : k + 1 = 5 := by omega
      rw [hk5]; decide
    · have hih := ih (by omega)
      have hstep : 9 * (k + 1 + 2) ^ 2 ≤ 4 * (9 * (k + 2) ^ 2) := by
        simp only [Nat.pow_two]
        have h1 : (k + 3) * (k + 3) ≤ 4 * ((k + 2) * (k + 2)) := by
          have : k + 3 ≤ 2 * (k + 2) := by omega
          calc (k + 3) * (k + 3) ≤ (2 * (k + 2)) * (2 * (k + 2)) := Nat.mul_le_mul this this
            _ = 4 * ((k + 2) * (k + 2)) := by
              rw [Nat.mul_assoc 2, Nat.mul_left_comm (k + 2) 2, ← Nat.mul_assoc 2 2]
        calc 9 * ((k + 3) * (k + 3)) ≤ 9 * (4 * ((k + 2) * (k + 2))) := Nat.mul_le_mul_left 9 h1
          _ = 4 * (9 * ((k + 2) * (k + 2))) := by ac_rfl
      calc 9 * (k + 1 + 2) ^ 2
          ≤ 4 * (9 * (k + 2) ^ 2) := hstep
        _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 hih
        _ = 4 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Explicit exponential dominance: for any `r` and `b ≥ 3 * r + 15`, `2^r * (b + 3)^2 ≤ 2^b`. -/
theorem pow2_mul_sq_add3_le {r b : Nat} (hb : 3 * r + 15 ≤ b) :
    2 ^ r * (b + 3) ^ 2 ≤ 2 ^ b := by
  let k := b / 3
  have hk5 : 5 ≤ k := by omega
  have hkr : r + 5 ≤ k := by omega
  have hb_le : b + 3 ≤ 3 * (k + 2) := by omega
  have hsq : (b + 3) ^ 2 ≤ 9 * (k + 2) ^ 2 := by
    have h1 : (b + 3) ^ 2 ≤ (3 * (k + 2)) ^ 2 := Nat.pow_le_pow_left hb_le 2
    rw [Nat.mul_pow] at h1
    simpa using h1
  have h4k : 4 ^ k = 2 ^ (2 * k) := by
    have : (4 : Nat) = 2 ^ 2 := by decide
    rw [this, ← Nat.pow_mul]
  have h9 := nine_mul_sq_le_four_pow hk5
  rw [h4k] at h9
  have hexp : r + 2 * k ≤ b := by omega
  calc 2 ^ r * (b + 3) ^ 2
      ≤ 2 ^ r * (9 * (k + 2) ^ 2) := Nat.mul_le_mul_left _ hsq
    _ ≤ 2 ^ r * 2 ^ (2 * k) := Nat.mul_le_mul_left _ h9
    _ = 2 ^ (r + 2 * k) := (Nat.pow_add 2 r (2 * k)).symm
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hexp

/-- Helper: if `2^(E * D) ≤ X^D` with `1 ≤ D`, then `2^E ≤ X`. -/
theorem pow_le_cancel_exp {A B D : Nat} (hD : 1 ≤ D) (h : A ^ D ≤ B ^ D) : A ≤ B := by
  by_cases hle : A ≤ B
  · exact hle
  · exfalso
    have hlt : B < A := by omega
    have := pow_strict_mono' (by omega : 0 < D) hlt
    omega

/-- Helper: `n ≤ 2^n` for all `n`. -/
theorem le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos n
    omega

/-- **Theorem 9.2(c) (Universal Fixed-$m$ Collatz Cycle Finiteness Theorem):**
Under `LMN1995_GeneralBound`, for **EVERY** fixed $m \ge 1$, EVERY positive $m$-cycle
`IsLatticeChainMin phases tMin tMin tMin` (`phases.length = m`, `1 ≤ tMin`) has total odd-step count
strictly bounded by the explicit constant `sumK phases < 2^(3 * m + 45)`!
(Combining with Theorem 9.2(a) immediately yields a finite upper bound on `tMin` as well.) -/
theorem theorem_9_2_universal_fixed_m_finiteness (hLMN : LMN1995_GeneralBound)
    {phases : List (Nat × Nat)} {tMin : Nat}
    (hne : phases ≠ []) (htMin : 1 ≤ tMin)
    (hcyc : IsLatticeChainMin phases tMin tMin tMin) :
    sumK phases < 2 ^ (3 * phases.length + 45) := by
  let m := phases.length
  let K := sumK phases
  let S := sumK phases + sumL phases
  have hm : 1 ≤ m := by
    cases phases with
    | nil => exact absurd rfl hne
    | cons _ _ => simp [m]
  by_cases hlt_bound : K < 2 ^ (3 * m + 45)
  · exact hlt_bound
  · exfalso
    have hK_ge : 2 ^ (3 * m + 45) ≤ K := by omega
    have hK2 : 2 ≤ K := by
      have : 2 ≤ 2 ^ (3 * m + 45) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
        (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    -- Step 1: log2 K ≥ 3 * m + 45 ≥ 48, so max (log2 K + 3) 21 = log2 K + 3
    let b := Nat.log2 K
    have hb_ge : 3 * m + 45 ≤ b := by
      exact (Nat.le_log2 (by omega)).mpr hK_ge
    have hmax : max (b + 3) 21 = b + 3 := by omega
    have hlmn_le : lmnBitBound K ≤ 27 * (b + 3) ^ 2 := by
      have hmax' : max (Nat.log2 K + 3) 21 = b + 3 := hmax
      show (107 * max (Nat.log2 K + 3) 21 * max (Nat.log2 K + 3) 21) / 4 ≤ 27 * (b + 3) ^ 2
      rw [hmax', Nat.mul_assoc, ← Nat.pow_two]
      omega
    -- Step 2: (2^m - 1) * (lmnBitBound K + m + 2) ≤ 2^b ≤ K
    have hdom : (2 ^ m - 1) * (lmnBitBound K + m + 2) ≤ K := by
      have hm_le_sq : m + 2 ≤ (b + 3) ^ 2 := by
        have h1 : m + 2 ≤ b + 3 := by omega
        have h2 : 1 ≤ b + 3 := by omega
        calc m + 2 ≤ b + 3 := h1
          _ = (b + 3) * 1 := (Nat.mul_one _).symm
          _ ≤ (b + 3) * (b + 3) := Nat.mul_le_mul_left _ h2
          _ = (b + 3) ^ 2 := (Nat.pow_two _).symm
      have hsum_le : lmnBitBound K + m + 2 ≤ 32 * (b + 3) ^ 2 := by omega
      have h2m_le : 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ _
      have h32 : 32 = 2 ^ 5 := by decide
      have hmul : (2 ^ m - 1) * (lmnBitBound K + m + 2) ≤ 2 ^ (m + 5) * (b + 3) ^ 2 := by
        calc (2 ^ m - 1) * (lmnBitBound K + m + 2)
            ≤ 2 ^ m * (32 * (b + 3) ^ 2) := Nat.mul_le_mul h2m_le hsum_le
          _ = (2 ^ m * 2 ^ 5) * (b + 3) ^ 2 := by rw [h32, ← Nat.mul_assoc]
          _ = 2 ^ (m + 5) * (b + 3) ^ 2 := by rw [← Nat.pow_add]
      have hpow_dom := pow2_mul_sq_add3_le (r := m + 5) (b := b) (by omega)
      have h2b_le : 2 ^ b ≤ K := two_pow_log2_le (by omega)
      exact Nat.le_trans hmul (Nat.le_trans hpow_dom h2b_le)
    -- Step 3: By Theorem 9.1 (p=1, q=2), 2^K ≤ (tMin + 1)^(2^m - 1), so 2^(lmnBitBound K + m + 2) ≤ tMin + 1!
    have h91 := theorem_9_1_height_simple phases tMin tMin hne (isLatticeChainMin_to_chain hcyc)
    have hD_pos : 1 ≤ 2 ^ m - 1 := by
      have : 2 ≤ 2 ^ m := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hm)
      omega
    have ht_pow : 2 ^ (lmnBitBound K + m + 2) ≤ tMin + 1 := by
      apply pow_le_cancel_exp (D := 2 ^ m - 1) hD_pos
      rw [← Nat.pow_mul, Nat.mul_comm (lmnBitBound K + m + 2) (2 ^ m - 1)]
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hdom) h91
    -- Step 4: Deduce m + 1 ≤ tMin and m * 2^(lmnBitBound K) + m < tMin + 1
    have hL_pos : 1 ≤ 2 ^ lmnBitBound K := Nat.two_pow_pos _
    have hm_lt_pow : m ≤ 2 ^ m := le_two_pow m
    have hbig : m * 2 ^ lmnBitBound K + m < tMin + 1 := by
      have h2m2 : 2 ^ (lmnBitBound K + m + 2) = 4 * (2 ^ m * 2 ^ lmnBitBound K) := by
        rw [Nat.pow_add, Nat.pow_add]
        have : (2 : Nat) ^ 2 = 4 := by decide
        rw [this]; ac_rfl
      have hm1 : m * 2 ^ lmnBitBound K ≤ 2 ^ m * 2 ^ lmnBitBound K :=
        Nat.mul_le_mul_right _ hm_lt_pow
      have hm2 : m ≤ 2 ^ m * 2 ^ lmnBitBound K :=
        Nat.le_trans hm_lt_pow (Nat.le_mul_of_pos_right _ hL_pos)
      have hpos_m : 0 < 2 ^ m * 2 ^ lmnBitBound K := Nat.mul_pos (Nat.two_pow_pos m) hL_pos
      omega
    have hm_le_prod : m ≤ m * 2 ^ lmnBitBound K := Nat.le_mul_of_pos_right m hL_pos
    have ht_ge : m + 1 ≤ tMin := by omega
    -- Step 5: Contradict Theorem 9.2(a) via lmn_cycle_contradiction!
    rcases theorem_9_2_m_cycle_product_bound hne htMin hcyc with ⟨hlt32, hprod⟩
    exact lmn_cycle_contradiction hLMN hm hK2 hlt32 ht_ge hprod hbig

/-! ## Section 3: Theorem 9.3 — Unconditional Pure-`Nat` Stopping-Time Verification `2 ≤ n ≤ 6000` -/

/-- Bounded fuel search checking whether `iter collatzShort s orig < orig` for some `1 ≤ s ≤ fuel`. -/
def dropsBelow (orig cur : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    let nxt := collatzShort cur
    if nxt < orig then true else dropsBelow orig nxt fuel

theorem dropsBelow_sound (orig cur fuel : Nat) (h : dropsBelow orig cur fuel = true) :
    ∃ s, 1 ≤ s ∧ iter collatzShort s cur < orig := by
  induction fuel generalizing cur with
  | zero => simp [dropsBelow] at h
  | succ fuel ih =>
    unfold dropsBelow at h
    dsimp only at h
    by_cases hlt : collatzShort cur < orig
    · exact ⟨1, by omega, by simpa [iter] using hlt⟩
    · rw [ite_eq_right (fun hc => absurd hc hlt)] at h
      rcases ih (collatzShort cur) h with ⟨s, hs, hdrop⟩
      refine ⟨s + 1, by omega, ?_⟩
      rw [iter_succ]
      exact hdrop

/-- Algebraic 1-step drop for even `n ≥ 2`. -/
theorem collatzShort_drop_even {n : Nat} (hn : 2 ≤ n) (hev : n % 2 = 0) :
    ∃ s, 1 ≤ s ∧ iter collatzShort s n < n :=
  ⟨1, by omega, by simp [iter, collatzShort_even hev]; omega⟩

/-- Algebraic 2-step drop for `n ≡ 1 (mod 4)` (`n ≥ 2`). -/
theorem collatzShort_drop_mod4_eq1 {n : Nat} (hn : 2 ≤ n) (h1 : n % 4 = 1) :
    ∃ s, 1 ≤ s ∧ iter collatzShort s n < n := by
  refine ⟨2, by omega, ?_⟩
  have hodd : n % 2 = 1 := by omega
  have hstep1 : collatzShort n = (3 * n + 1) / 2 := collatzShort_odd hodd
  have hev2 : ((3 * n + 1) / 2) % 2 = 0 := by omega
  have hstep2 : iter collatzShort 2 n = (3 * n + 1) / 2 / 2 := by
    simp only [iter, hstep1, collatzShort_even hev2]
  rw [hstep2]
  omega

/-- Algebraic 4-step drop for `n ≡ 3 (mod 16)` (`n ≥ 2`): `16k+3 → 24k+5 → 36k+8 → 18k+4 → 9k+2`. -/
theorem collatzShort_drop_mod16_eq3 {n : Nat} (hn : 2 ≤ n) (h3 : n % 16 = 3) :
    ∃ s, 1 ≤ s ∧ iter collatzShort s n < n := by
  refine ⟨4, by omega, ?_⟩
  let k := n / 16
  have hnk : n = 16 * k + 3 := by omega
  have hs1 : collatzShort (16 * k + 3) = 24 * k + 5 := by
    rw [collatzShort_odd (by omega)]; omega
  have hs2 : collatzShort (24 * k + 5) = 36 * k + 8 := by
    rw [collatzShort_odd (by omega)]; omega
  have hs3 : collatzShort (36 * k + 8) = 18 * k + 4 := by
    rw [collatzShort_even (by omega)]; omega
  have hs4 : collatzShort (18 * k + 4) = 9 * k + 2 := by
    rw [collatzShort_even (by omega)]; omega
  rw [hnk]
  simp only [iter, hs1, hs2, hs3, hs4]
  omega

/-- Kernel-verified stopping-time check for all remaining `n ≡ 7, 11, 15 (mod 16)` in `[2, 6000]`
(375 residues per class = 1125 numbers total, all dropping within 81 shortened steps!). -/
theorem check_stop_6000_rem :
    (List.range 15).all (fun blk =>
      (List.range 25).all (fun j =>
        let q := 25 * blk + j
        dropsBelow (16 * q + 7) (16 * q + 7) 81 &&
        dropsBelow (16 * q + 11) (16 * q + 11) 81 &&
        dropsBelow (16 * q + 15) (16 * q + 15) 81)) = true := by decide

/-- Every integer `2 ≤ n ≤ 6000` drops strictly below `n` under `collatzShort`! -/
theorem every_n_2_to_6000_drops {n : Nat} (hn2 : 2 ≤ n) (hn6000 : n ≤ 6000) :
    ∃ s, 1 ≤ s ∧ iter collatzShort s n < n := by
  by_cases hev : n % 2 = 0
  · exact collatzShort_drop_even hn2 hev
  · by_cases h1 : n % 4 = 1
    · exact collatzShort_drop_mod4_eq1 hn2 h1
    · by_cases h3 : n % 16 = 3
      · exact collatzShort_drop_mod16_eq3 hn2 h3
      · -- Remaining cases: n % 16 ∈ {7, 11, 15}, with q = n / 16 < 375
        let q := n / 16
        have hq_lt : q < 375 := by omega
        let blk := q / 25
        let j := q % 25
        have hblk : blk ∈ List.range 15 := List.mem_range.mpr (by omega)
        have hj : j ∈ List.range 25 := List.mem_range.mpr (by omega)
        have hok1 := List.all_eq_true.mp check_stop_6000_rem blk hblk
        have hok2 := List.all_eq_true.mp hok1 j hj
        have hq_eq : 25 * blk + j = q := by omega
        dsimp only at hok2
        rw [hq_eq] at hok2
        have h12 : (dropsBelow (16 * q + 7) (16 * q + 7) 81 &&
            dropsBelow (16 * q + 11) (16 * q + 11) 81) = true ∧
            dropsBelow (16 * q + 15) (16 * q + 15) 81 = true :=
          Bool.and_eq_true_iff.mp hok2
        have h7_11 : dropsBelow (16 * q + 7) (16 * q + 7) 81 = true ∧
            dropsBelow (16 * q + 11) (16 * q + 11) 81 = true :=
          Bool.and_eq_true_iff.mp h12.1
        have hcases : n = 16 * q + 7 ∨ n = 16 * q + 11 ∨ n = 16 * q + 15 := by omega
        rcases hcases with h7 | h11 | h15
        · rw [h7]; exact dropsBelow_sound _ _ 81 h7_11.1
        · rw [h11]; exact dropsBelow_sound _ _ 81 h7_11.2
        · rw [h15]; exact dropsBelow_sound _ _ 81 h12.2

/-- Every intermediate shortened-Collatz iterate along a single lattice phase `(k, l)` starting
at `tStart ≥ tMin` and ending at `tNext ≥ tMin` satisfies `tMin ≤ iter collatzShort s tStart`! -/
theorem lattice_phase_iter_ge_min {k l y tNext tMin s : Nat}
    (_hk : 1 ≤ k) (_hl : 1 ≤ l)
    (htMin_start : tMin ≤ latticeVal k y) (htMin_next : tMin ≤ tNext)
    (hstep : 2 ^ l * tNext = 3 ^ k * (y + 1) - 1)
    (hs : s ≤ k + l) :
    tMin ≤ iter collatzShort s (latticeVal k y) := by
  by_cases hup : s ≤ k
  · -- During the upward countdown (0 ≤ s ≤ k), iterates strictly increase!
    have hval := (theorem_1_3_iterated_step k y s hup).1
    rw [hval]
    have hle : latticeVal k y ≤ latticeVal (k - s) (3 ^ s * (y + 1) - 1) := by
      unfold latticeVal
      have hpos_y1 : 1 ≤ y + 1 := by omega
      have hpos_3 : 1 ≤ 3 ^ s * (y + 1) := Nat.mul_pos (pow_three_pos s) hpos_y1
      have hsub : 3 ^ s * (y + 1) - 1 + 1 = 3 ^ s * (y + 1) := by omega
      rw [hsub]
      have h23 : 2 ^ s ≤ 3 ^ s := Nat.pow_le_pow_left (by omega) s
      have hpow2 : 2 ^ k = 2 ^ (k - s) * 2 ^ s := by
        rw [← Nat.pow_add]; congr 1; omega
      have hmul : 2 ^ k * (y + 1) ≤ 2 ^ (k - s) * (3 ^ s * (y + 1)) := by
        calc 2 ^ k * (y + 1)
            = (2 ^ (k - s) * 2 ^ s) * (y + 1) := by rw [hpow2]
          _ = 2 ^ (k - s) * (2 ^ s * (y + 1)) := Nat.mul_assoc _ _ _
          _ ≤ 2 ^ (k - s) * (3 ^ s * (y + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h23)
      omega
    exact Nat.le_trans htMin_start hle
  · -- During the downward halvings (k < s ≤ k + l), iterates stay ≥ tNext ≥ tMin!
    have hge_k : k ≤ s := by omega
    let j := s - k
    have hj_le : j ≤ l := by omega
    have hs_eq : s = k + j := by omega
    rw [hs_eq, iter_add, theorem_1_3_collapse_short]
    have hH : latticeCollapse k y = 2 ^ l * tNext := by
      unfold latticeCollapse; exact hstep.symm
    rw [hH]
    have hdvd : 2 ^ j ∣ 2 ^ l * tNext := by
      refine ⟨2 ^ (l - j) * tNext, ?_⟩
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      congr 1; congr 1; omega
    rw [iter_collatzShort_even_halvings j (2 ^ l * tNext) hdvd]
    have hdiv : 2 ^ l * tNext / 2 ^ j = 2 ^ (l - j) * tNext := by
      have hpow : 2 ^ l * tNext = (2 ^ (l - j) * tNext) * 2 ^ j := by
        rw [Nat.mul_right_comm, ← Nat.pow_add]; congr 1; congr 1; omega
      rw [hpow, Nat.mul_div_cancel _ (Nat.two_pow_pos j)]
    rw [hdiv]
    have hpos : 1 ≤ 2 ^ (l - j) := Nat.two_pow_pos _
    exact Nat.le_trans htMin_next (Nat.le_mul_of_pos_left tNext hpos)

/-- Every shortened-Collatz iterate along a closed `IsLatticeChainMin` stays `≥ tMin` forever! -/
theorem chain_min_iter_ge {phases : List (Nat × Nat)} {tStart tEnd tMin : Nat}
    (htEnd : tMin ≤ tEnd) (hchain : IsLatticeChainMin phases tStart tEnd tMin) :
    iter collatzShort (sumK phases + sumL phases) tStart = tEnd ∧
    ∀ s, s ≤ sumK phases + sumL phases → tMin ≤ iter collatzShort s tStart := by
  induction phases generalizing tStart with
  | nil =>
    unfold IsLatticeChainMin at hchain
    subst hchain
    refine ⟨by simp [sumK, sumL], fun s hs => ?_⟩
    simp [sumK, sumL] at hs
    subst hs
    simpa [iter] using htEnd
  | cons hd rest ih =>
    rcases hd with ⟨k, l⟩
    rcases hchain with ⟨hge_start, y, tNext, hk, hl, ht, hstep, hrest⟩
    have hge_next : tMin ≤ tNext := by
      cases rest with
      | nil => unfold IsLatticeChainMin at hrest; subst hrest; exact htEnd
      | cons _ _ => exact hrest.1
    rcases ih hrest with ⟨hend_rest, hge_rest⟩
    have hone_end : iter collatzShort (k + l) tStart = tNext := by
      rw [ht, iter_add, theorem_1_3_collapse_short]
      have hH : latticeCollapse k y = 2 ^ l * tNext := by unfold latticeCollapse; exact hstep.symm
      rw [hH, iter_collatzShort_even_halvings l (2 ^ l * tNext) ⟨tNext, rfl⟩]
      rw [Nat.mul_comm (2 ^ l) tNext, Nat.mul_div_cancel _ (Nat.two_pow_pos l)]
    have hexp : sumK ((k, l) :: rest) + sumL ((k, l) :: rest) =
        (k + l) + (sumK rest + sumL rest) := by
      simp only [sumK, sumL]; omega
    refine ⟨?_, ?_⟩
    · rw [hexp, iter_add, hone_end, hend_rest]
    · intro s hs
      by_cases h1 : s ≤ k + l
      · rw [ht]
        exact lattice_phase_iter_ge_min hk hl (by rw [← ht]; exact hge_start) hge_next hstep h1
      · have hs_eq : s = (k + l) + (s - (k + l)) := by omega
        rw [hs_eq, iter_add, hone_end]
        exact hge_rest (s - (k + l)) (by omega)

/-- Periodic orbit helper: if `iter f P x = x` and `P ≥ 1`, then `iter f s x = iter f (s % P) x`. -/
theorem iter_mod_period {f : Nat → Nat} {P x : Nat} (_hP : 1 ≤ P) (hper : iter f P x = x) (s : Nat) :
    iter f s x = iter f (s % P) x := by
  have hmul : ∀ q, iter f (P * q) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, iter_add, ih, hper]
  have hdiv : s = P * (s / P) + s % P := (Nat.div_add_mod s P).symm
  conv => lhs; rw [hdiv]
  rw [iter_add, hmul (s / P)]

/-- **Theorem 9.3 (Unconditional Pure-`Nat` Lower Bound `tMin > 6000` on ALL Non-Trivial Cycles):**
For EVERY non-empty closed $m$-cycle `IsLatticeChainMin phases tMin tMin tMin` with `2 ≤ tMin`:
**`6000 < tMin`**! -/
theorem theorem_9_3_nontrivial_cycle_min_gt_6000 {phases : List (Nat × Nat)} {tMin : Nat}
    (hne : phases ≠ []) (htMin2 : 2 ≤ tMin)
    (hcyc : IsLatticeChainMin phases tMin tMin tMin) :
    6000 < tMin := by
  by_cases hgt : 6000 < tMin
  · exact hgt
  · exfalso
    have hle : tMin ≤ 6000 := by omega
    rcases every_n_2_to_6000_drops htMin2 hle with ⟨s, _hs, hdrop⟩
    rcases chain_min_iter_ge (Nat.le_refl tMin) hcyc with ⟨hper, hge⟩
    have hP_pos : 1 ≤ sumK phases + sumL phases := by
      cases phases with
      | nil => exact absurd rfl hne
      | cons hd rest =>
        rcases hd with ⟨k, l⟩
        rcases hcyc with ⟨_, _, _, hk, hl, _, _, _⟩
        simp only [sumK, sumL]; omega
    have hmod := iter_mod_period hP_pos hper s
    have hge_mod := hge (s % (sumK phases + sumL phases))
      (Nat.le_of_lt (Nat.mod_lt s (by omega)))
    rw [← hmod] at hge_mod
    omega

/-! ## Section 4: Theorem 9.4 — Global Non-Existence of ALL Non-Trivial $m$-Cycles for $1 \le m \le 6$ -/

-- Kernel-verified convergent margin certificates (all 0 axioms, < 0.7 seconds total!):

set_option exponentiation.threshold 2000 in
theorem conv_lo_p8_q8 : 2 ^ 1054 < 3 ^ 665 := by decide

set_option exponentiation.threshold 2000 in
theorem conv_margin_p7_q7 : (2 ^ 10 + 1) * 3 ^ 306 < 2 ^ 10 * 2 ^ 485 := by decide

set_option exponentiation.threshold 60000 in
theorem conv_margin_p9_q9 : (2 ^ 16 + 1) * 3 ^ 15601 < 2 ^ 16 * 2 ^ 24727 := by decide

set_option exponentiation.threshold 400000 in
theorem conv_lo_p12_q12 : 2 ^ 176251 < 3 ^ 111202 := by decide

set_option exponentiation.threshold 400000 in
theorem conv_margin_p13_q13 : (2 ^ 24 + 1) * 3 ^ 190537 < 2 ^ 24 * 2 ^ 301994 := by decide

/-- Zone 0 (`1 ≤ K ≤ 340`, `m ≤ 6`): depth-1 exponent selector `fastS0 K = ⌈K * log_2(3)⌉`
verifying both `2^(S - 1) ≤ 3^K` (minimality) and `3^K * 6001^6 ≤ 2^S * 6000^6`. -/
def fastS0 (K : Nat) : Nat :=
  let s := (K * 1585) / 1000
  if 3 ^ K < 2 ^ s then s else s + 1

def checkSmallK_m6 (K : Nat) : Bool :=
  let p3 := 3 ^ K
  let S := fastS0 K
  decide (2 ^ (S - 1) ≤ p3) && decide (p3 * 6001 ^ 6 ≤ 2 ^ S * 6000 ^ 6)

set_option exponentiation.threshold 2000 in
theorem checkSmallK_m6_all :
    (List.range 17).all (fun blk =>
      (List.range 20).all (fun j => checkSmallK_m6 (20 * blk + j + 1))) = true := by decide

/-- Monotonicity of `(tMin + 1)^m / tMin^m` in `tMin` and `m`:
if `6000 ≤ tMin`, `m ≤ 6`, and `3^K * 6001^6 ≤ 2^S * 6000^6`, then `3^K * (tMin + 1)^m ≤ 2^S * tMin^m`! -/
theorem zone0_m6_exclusion {m K S tMin : Nat}
    (hm6 : m ≤ 6) (hK1 : 1 ≤ K) (hK340 : K ≤ 340) (hlt : 3 ^ K < 2 ^ S)
    (ht6000 : 6000 ≤ tMin)
    (hprod : 2 ^ S * tMin ^ m < 3 ^ K * (tMin + 1) ^ m) :
    False := by
  let S0 := fastS0 K
  -- Extract checkSmallK_m6 K = true
  let idx := K - 1
  let blk := idx / 20
  let j := idx % 20
  have hok1 := List.all_eq_true.mp checkSmallK_m6_all blk (List.mem_range.mpr (by omega))
  have hok2 := List.all_eq_true.mp hok1 j (List.mem_range.mpr (by omega))
  have hKeq : 20 * blk + j + 1 = K := by omega
  rw [hKeq] at hok2
  unfold checkSmallK_m6 at hok2
  have hpair := Bool.and_eq_true_iff.mp hok2
  have hmin : 2 ^ (S0 - 1) ≤ 3 ^ K := of_decide_eq_true hpair.1
  have hbase6 : 3 ^ K * 6001 ^ 6 ≤ 2 ^ S0 * 6000 ^ 6 := of_decide_eq_true hpair.2
  have hS0_le : S0 ≤ S := by
    by_cases hltS : S < S0
    · have hle1 : S ≤ S0 - 1 := by omega
      have hpow : 2 ^ S ≤ 2 ^ (S0 - 1) := Nat.pow_le_pow_right (by omega) hle1
      omega
    · omega
  have hbaseS : 3 ^ K * 6001 ^ 6 ≤ 2 ^ S * 6000 ^ 6 :=
    Nat.le_trans hbase6 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hS0_le))
  -- Since tMin ≥ 6000, (tMin + 1) * 6000 ≤ tMin * 6001, so (tMin + 1)^m * 6000^m ≤ tMin^m * 6001^m
  have hrat1 : (tMin + 1) * 6000 ≤ tMin * 6001 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ]
    exact Nat.add_le_add_left ht6000 _
  have hrat_m : (tMin + 1) ^ m * 6000 ^ m ≤ tMin ^ m * 6001 ^ m := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left hrat1 m
  -- Since m ≤ 6, 6000^(6 - m) ≤ 6001^(6 - m), hence (tMin + 1)^m * 6000^6 ≤ tMin^m * 6001^6
  have hrat_6 : (tMin + 1) ^ m * 6000 ^ 6 ≤ tMin ^ m * 6001 ^ 6 := by
    have h6m : 6 = m + (6 - m) := by omega
    conv => lhs; rw [h6m, Nat.pow_add, ← Nat.mul_assoc]
    conv => rhs; rw [h6m, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul hrat_m (Nat.pow_le_pow_left (by omega) (6 - m))
  -- Combine hprod and hrat_6 to contradict hbaseS:
  have hpos6000 : 0 < 6000 ^ 6 := Nat.pow_pos (by omega)
  have hcontra : 2 ^ S * 6000 ^ 6 * tMin ^ m < 2 ^ S * 6000 ^ 6 * tMin ^ m := by
    calc 2 ^ S * 6000 ^ 6 * tMin ^ m
        = (2 ^ S * tMin ^ m) * 6000 ^ 6 := by ac_rfl
      _ < (3 ^ K * (tMin + 1) ^ m) * 6000 ^ 6 := Nat.mul_lt_mul_of_pos_right hprod hpos6000
      _ = 3 ^ K * ((tMin + 1) ^ m * 6000 ^ 6) := by ac_rfl
      _ ≤ 3 ^ K * (tMin ^ m * 6001 ^ 6) := Nat.mul_le_mul_left _ hrat_6
      _ = (3 ^ K * 6001 ^ 6) * tMin ^ m := by ac_rfl
      _ ≤ (2 ^ S * 6000 ^ 6) * tMin ^ m := Nat.mul_le_mul_right _ hbaseS
  exact Nat.lt_irrefl _ hcontra

private theorem heightExp41_le_2 : heightExp 41 65 2 * 41 ^ 4 ≤ 2944532766 := by decide
private theorem heightExp41_le_3 : heightExp 41 65 3 * 41 ^ 3 ≤ 2944532766 := by decide
private theorem heightExp41_le_4 : heightExp 41 65 4 * 41 ^ 2 ≤ 2944532766 := by decide
private theorem heightExp41_le_5 : heightExp 41 65 5 * 41 ≤ 2944532766 := by decide
private theorem heightExp41_eq_6 : heightExp 41 65 6 = 2944532766 := by decide
private theorem pow41_5_eq : 41 ^ 5 = 115856201 := by decide

/-- Monotonicity of `heightExp 41 65 m / 41^(m - 1)` for `1 ≤ m ≤ 6`:
for EVERY `1 ≤ m ≤ 6` and any `m`-phase chain starting at `tMin`,
`2^(115856201 * K) ≤ (tMin + 1)^2944532766` (uniform sharpest exponent `c_6 = 41^5 / D_6(41, 65)`!). -/
theorem height_sharp41_le6 {phases : List (Nat × Nat)} {tStart tEnd : Nat}
    (hm1 : 1 ≤ phases.length) (hm6 : phases.length ≤ 6)
    (hchain : IsLatticeChain phases tStart tEnd) :
    2 ^ (115856201 * sumK phases) ≤ (tStart + 1) ^ 2944532766 := by
  have hne : phases ≠ [] := by intro h; rw [h] at hm1; simp at hm1
  have h91 := theorem_9_1_height_sharp41 phases tStart tEnd hne hchain
  have hcases : phases.length = 1 ∨ phases.length = 2 ∨ phases.length = 3 ∨
                phases.length = 4 ∨ phases.length = 5 ∨ phases.length = 6 := by omega
  have ht1 : 1 ≤ tStart + 1 := by omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6
  · rw [h1] at h91
    have hD1 : heightExp 41 65 1 = 1 := by decide
    have h41_0 : 41 ^ (1 - 1) = 1 := by decide
    rw [hD1, h41_0, Nat.one_mul, Nat.pow_one] at h91
    have hp := Nat.pow_le_pow_left h91 115856201
    have hleft : (2 ^ sumK phases) ^ 115856201 = 2 ^ (115856201 * sumK phases) :=
      (Nat.pow_mul 2 (sumK phases) 115856201).symm.trans (by rw [Nat.mul_comm])
    rw [hleft] at hp
    have h115_le : 115856201 ≤ 2944532766 := by omega
    have hstep_pow : (tStart + 1) ^ 115856201 ≤ (tStart + 1) ^ 2944532766 :=
      Nat.pow_le_pow_right (Nat.zero_lt_succ tStart) h115_le
    exact Nat.le_trans hp hstep_pow
  · rw [h2] at h91
    have hp := Nat.pow_le_pow_left h91 (41 ^ 4)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at hp
    have heq : 41 ^ (2 - 1) * sumK phases * 41 ^ 4 = 115856201 * sumK phases := by
      have : 41 ^ (2 - 1) * 41 ^ 4 = 115856201 := by decide
      calc 41 ^ (2 - 1) * sumK phases * 41 ^ 4 = (41 ^ (2 - 1) * 41 ^ 4) * sumK phases := by ac_rfl
        _ = 115856201 * sumK phases := by rw [this]
    rw [heq] at hp
    exact Nat.le_trans hp (Nat.pow_le_pow_right ht1 heightExp41_le_2)
  · rw [h3] at h91
    have hp := Nat.pow_le_pow_left h91 (41 ^ 3)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at hp
    have heq : 41 ^ (3 - 1) * sumK phases * 41 ^ 3 = 115856201 * sumK phases := by
      have : 41 ^ (3 - 1) * 41 ^ 3 = 115856201 := by decide
      calc 41 ^ (3 - 1) * sumK phases * 41 ^ 3 = (41 ^ (3 - 1) * 41 ^ 3) * sumK phases := by ac_rfl
        _ = 115856201 * sumK phases := by rw [this]
    rw [heq] at hp
    exact Nat.le_trans hp (Nat.pow_le_pow_right ht1 heightExp41_le_3)
  · rw [h4] at h91
    have hp := Nat.pow_le_pow_left h91 (41 ^ 2)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at hp
    have heq : 41 ^ (4 - 1) * sumK phases * 41 ^ 2 = 115856201 * sumK phases := by
      have : 41 ^ (4 - 1) * 41 ^ 2 = 115856201 := by decide
      calc 41 ^ (4 - 1) * sumK phases * 41 ^ 2 = (41 ^ (4 - 1) * 41 ^ 2) * sumK phases := by ac_rfl
        _ = 115856201 * sumK phases := by rw [this]
    rw [heq] at hp
    exact Nat.le_trans hp (Nat.pow_le_pow_right ht1 heightExp41_le_4)
  · rw [h5] at h91
    have hp := Nat.pow_le_pow_left h91 41
    rw [← Nat.pow_mul, ← Nat.pow_mul] at hp
    have heq : 41 ^ (5 - 1) * sumK phases * 41 = 115856201 * sumK phases := by
      have : 41 ^ (5 - 1) * 41 = 115856201 := by decide
      calc 41 ^ (5 - 1) * sumK phases * 41 = (41 ^ (5 - 1) * 41) * sumK phases := by ac_rfl
        _ = 115856201 * sumK phases := by rw [this]
    rw [heq] at hp
    exact Nat.le_trans hp (Nat.pow_le_pow_right ht1 heightExp41_le_5)
  · rw [h6] at h91
    rw [heightExp41_eq_6] at h91
    have h5eq : 41 ^ (6 - 1) = 115856201 := pow41_5_eq
    rw [h5eq] at h91
    exact h91

/-- Helper extracting `2^E ≤ tMin + 1` from `height_sharp41_le6` whenever `2944532766 * E ≤ 115856201 * K`. -/
theorem tMin_pow2_of_sharp41 {phases : List (Nat × Nat)} {tMin E : Nat}
    (hm1 : 1 ≤ phases.length) (hm6 : phases.length ≤ 6)
    (hcyc : IsLatticeChainMin phases tMin tMin tMin)
    (hE : 2944532766 * E ≤ 115856201 * sumK phases) :
    2 ^ E ≤ tMin + 1 := by
  have h := height_sharp41_le6 hm1 hm6 (isLatticeChainMin_to_chain hcyc)
  apply pow_le_cancel_exp (D := 2944532766) (by omega)
  have hleft : (2 ^ E) ^ 2944532766 = 2 ^ (2944532766 * E) :=
    (Nat.pow_mul 2 E 2944532766).symm.trans (by rw [Nat.mul_comm])
  rw [hleft]
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hE) h

private theorem det_p7_p8 : 485 * 665 = 1054 * 306 + 1 := by decide
private theorem det_p9_p10 : 24727 * 31867 = 50508 * 15601 + 1 := by decide
private theorem det_p13_p12 : 301994 * 111202 = 176251 * 190537 + 1 := by decide

/-- **Theorem 9.4(a) (Unconditional Pure-`Nat` Exclusion of ALL Non-Trivial $m$-Cycles for
`1 ≤ m ≤ 6` up to `K ≤ 301,738`):**
Zero hypotheses, zero custom axioms: EVERY non-trivial Collatz $m$-cycle with `1 ≤ m ≤ 6`
and `2 ≤ tMin` MUST have total odd-step count **`301739 ≤ sumK phases`**! -/
theorem theorem_9_4_unconditional_m1_to_6_up_to_301738
    {phases : List (Nat × Nat)} {tMin : Nat}
    (hm1 : 1 ≤ phases.length) (hm6 : phases.length ≤ 6) (htMin2 : 2 ≤ tMin)
    (hcyc : IsLatticeChainMin phases tMin tMin tMin) :
    301739 ≤ sumK phases := by
  have hne : phases ≠ [] := by intro h; rw [h] at hm1; simp at hm1
  have ht6000 : 6000 < tMin := theorem_9_3_nontrivial_cycle_min_gt_6000 hne htMin2 hcyc
  rcases theorem_9_2_m_cycle_product_bound hne (by omega) hcyc with ⟨hlt, hprod⟩
  let m := phases.length
  let K := sumK phases
  have hK1 : 1 ≤ K := by
    cases phases with
    | nil => exact absurd rfl hne
    | cons hd rest =>
      rcases hd with ⟨k, l⟩
      rcases hcyc with ⟨_, _, _, hk, _, _, _, _⟩
      simp only [K, sumK]; omega
  by_cases h301 : 301739 ≤ K
  · exact h301
  · exfalso
    by_cases hz0 : K ≤ 340
    · exact zone0_m6_exclusion hm6 hK1 hz0 hlt (by omega) hprod
    · by_cases hz1 : K ≤ 970
      · -- Zone 1: (p7/q7 = 485/306, p8/q8 = 1054/665), D = 2^10 = 1024, K ≥ 341 => tMin ≥ 2^13 - 1 = 8191!
        have hE1 : 2944532766 * 13 ≤ 115856201 * K := by
          have h1 : 2944532766 * 13 ≤ 115856201 * 341 := by decide
          exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        have ht_big : 2 ^ 13 ≤ tMin + 1 := tMin_pow2_of_sharp41 hm1 hm6 hcyc hE1
        have hcond : m * 306 * (2 ^ 10 + K) ≤ K * tMin := by
          have h1 : m * 306 * (2 ^ 10 + K) ≤ 6 * 306 * (1024 + K) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm6)
          have h2 : K * 8191 ≤ K * tMin := Nat.mul_le_mul_left K (by omega)
          have h3 : 6 * 306 * (1024 + K) ≤ K * 8191 := by
            have hA : 6 * 306 * (1024 + K) = 1880064 + 1836 * K := by
              rw [Nat.mul_add]
            have hB : 1880064 ≤ 341 * 6355 := by decide
            have hC : 341 * 6355 ≤ K * 6355 := Nat.mul_le_mul_right _ (by omega)
            have hD : K * 6355 + 1836 * K = K * 8191 := by
              rw [Nat.mul_comm 1836 K, ← Nat.mul_add]
            rw [hA, ← hD]
            exact Nat.add_le_add_right (Nat.le_trans hB hC) _
          exact Nat.le_trans h1 (Nat.le_trans h3 h2)
        have hpos1024 : 1 ≤ 2 ^ 10 := by decide
        have hpos306 : 1 ≤ 306 := by decide
        exact theorem_9_2_convergent_margin_exclusion (pUp := 485) (qUp := 306)
          (pLo := 1054) (qLo := 665) (D := 2 ^ 10)
          hpos1024 (by omega) hpos306 conv_lo_p8_q8 conv_margin_p7_q7 det_p7_p8
          hK1 (by omega) hlt hprod hcond
      · by_cases hz2 : K ≤ 47467
        · -- Zone 2: (p9/q9 = 24727/15601, p10/q10 = 50508/31867), D = 2^16 = 65536, K ≥ 971 => tMin ≥ 2^30 - 1!
          have hE2 : 2944532766 * 30 ≤ 115856201 * K := by
            have h1 : 2944532766 * 30 ≤ 115856201 * 971 := by decide
            exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (by omega))
          have ht_big : 2 ^ 30 ≤ tMin + 1 := tMin_pow2_of_sharp41 hm1 hm6 hcyc hE2
          have h2_30 : (2 : Nat) ^ 30 = 1073741824 := by decide
          rw [h2_30] at ht_big
          have hcond : m * 15601 * (2 ^ 16 + K) ≤ K * tMin := by
            have h1 : m * 15601 * (2 ^ 16 + K) ≤ 6 * 15601 * (65536 + K) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm6)
            have h2 : K * 1073741823 ≤ K * tMin := Nat.mul_le_mul_left K (by omega)
            have h3 : 6 * 15601 * (65536 + K) ≤ K * 1073741823 := by
              have hA : 6 * 15601 * (65536 + K) ≤ 6 * 15601 * (65536 + 47467) :=
                Nat.mul_le_mul_left _ (by omega)
              have hB : 6 * 15601 * (65536 + 47467) ≤ 971 * 1073741823 := by decide
              have hC : 971 * 1073741823 ≤ K * 1073741823 := Nat.mul_le_mul_right _ (by omega)
              exact Nat.le_trans hA (Nat.le_trans hB hC)
            exact Nat.le_trans h1 (Nat.le_trans h3 h2)
          have hpos16 : 1 ≤ 2 ^ 16 := by decide
          have hpos15601 : 1 ≤ 15601 := by decide
          exact theorem_9_2_convergent_margin_exclusion (pUp := 24727) (qUp := 15601)
            (pLo := 50508) (qLo := 31867) (D := 2 ^ 16)
            hpos16 (by omega) hpos15601 convergent_lower_p10_q10 conv_margin_p9_q9 det_p9_p10
            hK1 (by omega) hlt hprod hcond
        · -- Zone 3: (p13/q13 = 301994/190537, p12/q12 = 176251/111202), D = 2^24 = 16777216, K ≥ 47468 => tMin ≥ 2^32 - 1!
          have hE3 : 2944532766 * 32 ≤ 115856201 * K := by
            have h1 : 2944532766 * 32 ≤ 115856201 * 47468 := by decide
            exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (by omega))
          have ht_big : 2 ^ 32 ≤ tMin + 1 := tMin_pow2_of_sharp41 hm1 hm6 hcyc hE3
          have h2_32 : (2 : Nat) ^ 32 = 4294967296 := by decide
          rw [h2_32] at ht_big
          have hcond : m * 190537 * (2 ^ 24 + K) ≤ K * tMin := by
            have h1 : m * 190537 * (2 ^ 24 + K) ≤ 6 * 190537 * (16777216 + K) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm6)
            have h2 : K * 4294967295 ≤ K * tMin := Nat.mul_le_mul_left K (by omega)
            have h3 : 6 * 190537 * (16777216 + K) ≤ K * 4294967295 := by
              have hA : 6 * 190537 * (16777216 + K) ≤ 6 * 190537 * (16777216 + 301738) :=
                Nat.mul_le_mul_left _ (by omega)
              have hB : 6 * 190537 * (16777216 + 301738) ≤ 47468 * 4294967295 := by decide
              have hC : 47468 * 4294967295 ≤ K * 4294967295 := Nat.mul_le_mul_right _ (by omega)
              exact Nat.le_trans hA (Nat.le_trans hB hC)
            exact Nat.le_trans h1 (Nat.le_trans h3 h2)
          have hpos24 : 1 ≤ 2 ^ 24 := by decide
          have hpos190537 : 1 ≤ 190537 := by decide
          exact theorem_9_2_convergent_margin_exclusion (pUp := 301994) (qUp := 190537)
            (pLo := 176251) (qLo := 111202) (D := 2 ^ 24)
            hpos24 (by omega) hpos190537 conv_lo_p12_q12 conv_margin_p13_q13 det_p13_p12
            hK1 (by omega) hlt hprod hcond

/-- Arithmetic induction for Zone 4 (`b ≥ 19`):
`2944532766 * (107 * (b + 3)^2 + 16) ≤ 4 * 115856201 * 2^b`. -/
theorem zone4_log_dom {b : Nat} (hb : 19 ≤ b) :
    2944532766 * (107 * (b + 3) ^ 2 + 16) ≤ 4 * 115856201 * 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hbase : b < 19
    · have hb19 : b + 1 = 19 := by omega
      rw [hb19]; decide
    · have hih := ih (by omega)
      have hsq : 107 * (b + 1 + 3) ^ 2 + 16 ≤ 2 * (107 * (b + 3) ^ 2 + 16) := by
        have hadd4 : b + 1 + 3 = b + 4 := by omega
        rw [hadd4]
        simp only [Nat.pow_two]
        have h1 : (b + 4) * (b + 4) = b * b + 8 * b + 16 := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
        have h2 : (b + 3) * (b + 3) = b * b + 6 * b + 9 := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
        have hb19 : 19 ≤ b := by omega
        have hbb : 19 * b ≤ b * b := Nat.mul_le_mul_right b hb19
        omega
      have h2 : 4 * 115856201 * 2 ^ (b + 1) = 2 * (4 * 115856201 * 2 ^ b) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [h2]
      calc 2944532766 * (107 * (b + 1 + 3) ^ 2 + 16)
          ≤ 2944532766 * (2 * (107 * (b + 3) ^ 2 + 16)) := Nat.mul_le_mul_left _ hsq
        _ = 2 * (2944532766 * (107 * (b + 3) ^ 2 + 16)) := by ac_rfl
        _ ≤ 2 * (4 * 115856201 * 2 ^ b) := Nat.mul_le_mul_left 2 hih

/-- **Theorem 9.4(b) (Complete Global Non-Existence of ALL Non-Trivial $m$-Cycles for $1 \le m \le 6$):**
Under `LMN1995_GeneralBound` (Laurent–Mignotte–Nesterenko 1995 Corollary 2),
**NO non-trivial Collatz 1-cycle, 2-cycle, 3-cycle, 4-cycle, 5-cycle, or 6-cycle exists in $\mathbb{N}^+$**!
(Unifies Steiner 1977, Simons 2005, and Simons–de Weger 2005 for $1 \le m \le 6$ in pure Lean 4.) -/
theorem theorem_9_4_global_no_m1_to_6_cycles (hLMN : LMN1995_GeneralBound)
    {phases : List (Nat × Nat)} {tMin : Nat}
    (hm1 : 1 ≤ phases.length) (hm6 : phases.length ≤ 6) (htMin2 : 2 ≤ tMin)
    (hcyc : IsLatticeChainMin phases tMin tMin tMin) :
    False := by
  have hne : phases ≠ [] := by intro h; rw [h] at hm1; simp at hm1
  have hK301 : 301739 ≤ sumK phases :=
    theorem_9_4_unconditional_m1_to_6_up_to_301738 hm1 hm6 htMin2 hcyc
  have ht6000 : 6000 < tMin := theorem_9_3_nontrivial_cycle_min_gt_6000 hne htMin2 hcyc
  rcases theorem_9_2_m_cycle_product_bound hne (by omega) hcyc with ⟨hlt, hprod⟩
  let K := sumK phases
  let m := phases.length
  -- Show 2944532766 * (lmnBitBound K + 4) ≤ 115856201 * K for ALL K ≥ 301739
  have hE : 2944532766 * (lmnBitBound K + 4) ≤ 115856201 * K := by
    let b := Nat.log2 K
    by_cases hb18 : b ≤ 18
    · have hmax : max (Nat.log2 K + 3) 21 = 21 := by omega
      have hL : lmnBitBound K = 11796 := by
        show (107 * max (Nat.log2 K + 3) 21 * max (Nat.log2 K + 3) 21) / 4 = 11796
        rw [hmax]
      rw [hL]; omega
    · have hb19 : 19 ≤ b := by omega
      have hmax : max (Nat.log2 K + 3) 21 = b + 3 := by omega
      have hL4 : 4 * (lmnBitBound K + 4) ≤ 107 * (b + 3) ^ 2 + 16 := by
        show 4 * ((107 * max (Nat.log2 K + 3) 21 * max (Nat.log2 K + 3) 21) / 4 + 4) ≤
          107 * (b + 3) ^ 2 + 16
        rw [hmax, Nat.mul_assoc, ← Nat.pow_two]
        omega
      have h2b_le : 2 ^ b ≤ K := two_pow_log2_le (by omega)
      have hdom := zone4_log_dom hb19
      have h4mul : 4 * (2944532766 * (lmnBitBound K + 4)) ≤ 4 * (115856201 * K) := by
        calc 4 * (2944532766 * (lmnBitBound K + 4))
            = 2944532766 * (4 * (lmnBitBound K + 4)) := by ac_rfl
          _ ≤ 2944532766 * (107 * (b + 3) ^ 2 + 16) := Nat.mul_le_mul_left _ hL4
          _ ≤ 4 * 115856201 * 2 ^ b := hdom
          _ ≤ 4 * 115856201 * K := Nat.mul_le_mul_left _ h2b_le
          _ = 4 * (115856201 * K) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left h4mul (by decide)
  have ht_pow : 2 ^ (lmnBitBound K + 4) ≤ tMin + 1 :=
    tMin_pow2_of_sharp41 hm1 hm6 hcyc hE
  -- Since m ≤ 6, m * 2^L + m < 16 * 2^L = 2^(L + 4) ≤ tMin + 1!
  have hbig : m * 2 ^ lmnBitBound K + m < tMin + 1 := by
    have hpow4 : 2 ^ (lmnBitBound K + 4) = 16 * 2 ^ lmnBitBound K := by
      rw [Nat.pow_add, Nat.mul_comm]
    have hposL : 1 ≤ 2 ^ lmnBitBound K := Nat.two_pow_pos _
    have hm_le : m * 2 ^ lmnBitBound K ≤ 6 * 2 ^ lmnBitBound K :=
      Nat.mul_le_mul_right _ hm6
    omega
  exact lmn_cycle_contradiction hLMN hm1 (by omega) hlt (by omega) hprod hbig

end CollatzResearch

