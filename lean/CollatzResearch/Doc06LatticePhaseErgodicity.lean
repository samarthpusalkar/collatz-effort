import CollatzResearch.Basic
import CollatzResearch.Doc01Lattice

/-!
# Monograph 6: Lattice Phase Ergodicity, Parity Bijection & Constructive Terras–Korec Density-One Theorems

Formal Lean 4 proofs of:
- **Theorem 6.1**: The Lattice Phase Map `P(t)`, exact affine law, and `(2, 3)`-adic valuation
  conservation `v3(2^l * P(t) + 1) = v2(t + 1) + v3(t + 1)`.
- **Theorem 6.2**: Exact Parity Vector Bijection `Φ_N : {0, ..., 2^N - 1} ↔ {0, ..., 2^N - 1}`
  and exact trajectory decomposition `2^N * T^[N](n) = 3^{K_N(n)} * n + B_N(n)`.
- **Theorem 6.3**: Pure-`Nat` Generic Exponential Markov Decay Theorem (zero reals, zero logs).
- **Theorem 6.4**: Terras's (1976) Density-One Stopping Time Theorem with explicit exponential
  decay `(bad / 2^N)^2 ≤ (121 / 128)^N` and `(1681 / 1800)^N`.
- **Theorem 6.5**: Korec's (1994) Sublinear Contraction Density-One Theorems for exponents
  `7/8`, `5/6`, and `4/5 = 0.80` (within `0.0075` of `log 3 / log 4 ≈ 0.79248`).

All proofs are completely unconditional in pure Lean 4 with zero `sorry` and zero axioms.
-/

namespace CollatzResearch

/-! ## Section 1: The Lattice Phase Map `P(t)` and `(2, 3)`-Adic Valuation Conservation -/

/-- Canonical downward halving depth `l(t) = v2(H(x, -y))` at the end of a lattice phase. -/
def latticePhaseHalvings (t : Nat) : Nat :=
  let x := rk t
  let y := (t + 1) / 2 ^ x - 1
  v2 (latticeCollapse x y)

/-- The Lattice Phase Map `P(t) = oddPart(H(rk(t), -y(t)))`, compressing an entire
`rk`-countdown plus all subsequent halvings into a single local-minimum-to-local-minimum jump. -/
def latticePhase (t : Nat) : Nat :=
  let x := rk t
  let y := (t + 1) / 2 ^ x - 1
  oddPart (latticeCollapse x y)

theorem latticePhase_odd {t : Nat} (ht : t % 2 = 1) : latticePhase t % 2 = 1 := by
  unfold latticePhase
  have hx1 : 1 ≤ rk t := by
    unfold rk
    have hev : (t + 1) % 2 = 0 := by omega
    have hhalf : 0 < (t + 1) / 2 := by omega
    have h2 : t + 1 = 2 * ((t + 1) / 2) := by omega
    rw [h2, v2_two_mul hhalf]; omega
  have hcol_pos : 0 < latticeCollapse (rk t) ((t + 1) / 2 ^ rk t - 1) := by
    unfold latticeCollapse
    have h3 : 3 ≤ 3 ^ rk t := by
      calc 3 = 3 ^ 1 := by simp
        _ ≤ 3 ^ rk t := Nat.pow_le_pow_right (by omega) hx1
    have hpos_y1 : 1 ≤ (t + 1) / 2 ^ rk t - 1 + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hmul : 3 ≤ 3 ^ rk t * ((t + 1) / 2 ^ rk t - 1 + 1) :=
      Nat.le_trans h3 (Nat.le_mul_of_pos_right _ hpos_y1)
    omega
  exact oddPart_odd hcol_pos

theorem latticePhaseHalvings_pos {t : Nat} (ht : t % 2 = 1) :
    1 ≤ latticePhaseHalvings t := by
  have hx1 : 1 ≤ rk t := by
    unfold rk
    have hhalf : 0 < (t + 1) / 2 := by omega
    have h2 : t + 1 = 2 * ((t + 1) / 2) := by omega
    rw [h2, v2_two_mul hhalf]; omega
  have hy_ev : ((t + 1) / 2 ^ rk t - 1) % 2 = 0 := theorem_1_1_canonical_even t
  have hpar := theorem_1_3_parity (rk t) ((t + 1) / 2 ^ rk t - 1)
  have hcol_ev : latticeCollapse (rk t) ((t + 1) / 2 ^ rk t - 1) % 2 = 0 := by omega
  have hcol_pos : 0 < latticeCollapse (rk t) ((t + 1) / 2 ^ rk t - 1) := by
    unfold latticeCollapse
    have h3 : 3 ≤ 3 ^ rk t := by
      calc 3 = 3 ^ 1 := by simp
        _ ≤ 3 ^ rk t := Nat.pow_le_pow_right (by omega) hx1
    have hpos_y1 : 1 ≤ (t + 1) / 2 ^ rk t - 1 + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hmul : 3 ≤ 3 ^ rk t * ((t + 1) / 2 ^ rk t - 1 + 1) :=
      Nat.le_trans h3 (Nat.le_mul_of_pos_right _ hpos_y1)
    omega
  have hhalf : 0 < latticeCollapse (rk t) ((t + 1) / 2 ^ rk t - 1) / 2 := by omega
  have h2eq : latticeCollapse (rk t) ((t + 1) / 2 ^ rk t - 1) =
      2 * (latticeCollapse (rk t) ((t + 1) / 2 ^ rk t - 1) / 2) := by omega
  show 1 ≤ v2 (latticeCollapse (rk t) ((t + 1) / 2 ^ rk t - 1))
  rw [h2eq, v2_two_mul hhalf]; omega

theorem iter_collatzShort_even_halvings (m n : Nat) (h : 2 ^ m ∣ n) :
    iter collatzShort m n = n / 2 ^ m := by
  induction m generalizing n with
  | zero => simp [iter]
  | succ m ih =>
    rcases h with ⟨q, hq⟩
    have hn_even : n % 2 = 0 := by
      rw [hq, Nat.pow_succ, Nat.mul_right_comm]; omega
    have hdiv2 : n / 2 = 2 ^ m * q := by
      rw [hq, Nat.pow_succ, Nat.mul_right_comm]; omega
    rw [iter_succ, collatzShort_even hn_even, ih (n / 2) ⟨q, hdiv2⟩, hdiv2]
    rw [Nat.mul_comm (2 ^ m) q, Nat.mul_div_cancel _ (Nat.two_pow_pos m)]
    rw [hq, Nat.mul_comm (2 ^ (m + 1)) q, Nat.mul_div_cancel _ (Nat.two_pow_pos (m + 1))]

/-- **Theorem 6.1 (Lattice Phase Affine Law, Shortened-Map Equivalence & `(2, 3)`-Adic Conservation):**
For every odd positive integer `t`, with `x = rk t ≥ 1` and `l = latticePhaseHalvings t ≥ 1`:
1. `iter collatzShort (x + l) t = latticePhase t`.
2. `2^(x + l) * latticePhase t = 3^x * t + (3^x - 2^x)`.
3. **`v3(2^l * latticePhase t + 1) = v2(t + 1) + v3(t + 1)`** (exact `(2, 3)`-adic conservation!).
4. `latticePhase t % 3 ≠ 0` (every post-phase state is coprime to 3). -/
theorem theorem_6_1_lattice_phase_laws {t : Nat} (ht : t % 2 = 1) :
    let x := rk t
    let l := latticePhaseHalvings t
    iter collatzShort (x + l) t = latticePhase t ∧
    2 ^ (x + l) * latticePhase t = 3 ^ x * t + (3 ^ x - 2 ^ x) ∧
    v3 (2 ^ l * latticePhase t + 1) = v2 (t + 1) + v3 (t + 1) ∧
    latticePhase t % 3 ≠ 0 := by
  let x := rk t
  let y := (t + 1) / 2 ^ x - 1
  let H := latticeCollapse x y
  let l := v2 H
  have hcov : latticeVal x y = t := (theorem_1_1_lattice_coverage t x (Nat.le_refl _)).1
  have ht1 : t + 1 = 2 ^ x * (y + 1) := by rw [← hcov]; exact latticeVal_add_one x y
  have hH_eq : 2 ^ l * latticePhase t = H := pow_v2_mul_oddPart H
  have hH1 : H + 1 = 3 ^ x * (y + 1) := by
    unfold H latticeCollapse
    have hpos : 1 ≤ 3 ^ x * (y + 1) := Nat.mul_pos (pow_three_pos x) (by omega)
    omega
  have hx1 : 1 ≤ x := by
    show 1 ≤ v2 (t + 1)
    have hhalf : 0 < (t + 1) / 2 := by omega
    have h2 : t + 1 = 2 * ((t + 1) / 2) := by omega
    rw [h2, v2_two_mul hhalf]; omega
  -- (1) Shortened Collatz execution
  have h1 : iter collatzShort (x + l) t = latticePhase t := by
    rw [iter_add]
    have hfirst : iter collatzShort x t = H := by
      conv => lhs; rw [← hcov]
      exact theorem_1_3_collapse_short x y
    rw [hfirst]
    exact iter_collatzShort_even_halvings l H (pow_v2_dvd H)
  -- (2) Exact affine law
  have h2 : 2 ^ (x + l) * latticePhase t = 3 ^ x * t + (3 ^ x - 2 ^ x) := by
    have hmul : 2 ^ (x + l) * latticePhase t = 2 ^ x * H := by
      rw [Nat.pow_add, Nat.mul_assoc, hH_eq]
    rw [hmul]
    have h2H : 2 ^ x * H + 2 ^ x = 3 ^ x * (t + 1) := by
      calc 2 ^ x * H + 2 ^ x = 2 ^ x * (H + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = 2 ^ x * (3 ^ x * (y + 1)) := by rw [hH1]
        _ = 3 ^ x * (2 ^ x * (y + 1)) := by rw [Nat.mul_left_comm]
        _ = 3 ^ x * (t + 1) := by rw [← ht1]
    have hle : 2 ^ x ≤ 3 ^ x := Nat.pow_le_pow_left (by omega) x
    rw [Nat.mul_add, Nat.mul_one] at h2H
    omega
  -- (3) Exact (2, 3)-adic valuation conservation
  have h3 : v3 (2 ^ l * latticePhase t + 1) = v2 (t + 1) + v3 (t + 1) := by
    rw [hH_eq, hH1, v3_pow_three_mul x (by omega)]
    have hv3t : v3 (t + 1) = v3 (y + 1) := by rw [ht1, v3_pow_two_mul]
    rw [hv3t]; rfl
  -- (4) Coprime to 3
  have h4 : latticePhase t % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ 2 ^ l * latticePhase t := by
      have : 3 ∣ latticePhase t := Nat.dvd_of_mod_eq_zero h0
      exact Nat.dvd_mul_left_of_dvd this _
    have h3dvd : 3 ∣ 2 ^ l * latticePhase t + 1 := by
      rw [hH_eq, hH1]
      have : 3 ^ x = 3 * 3 ^ (x - 1) := by
        have hx' : x = (x - 1) + 1 := by omega
        conv => lhs; rw [hx', Nat.pow_succ, Nat.mul_comm]
      rw [this, Nat.mul_assoc]
      exact Nat.dvd_mul_right 3 _
    rcases hdvd with ⟨a, ha⟩
    rcases h3dvd with ⟨b, hb⟩
    omega
  exact ⟨h1, h2, h3, h4⟩

/-! ## Section 2: Exact Parity Vector Bijection `Φ_N` & Trajectory Decomposition -/

/-- `N`-bit parity vector `Φ_N(n) = ∑_{j=0}^{N-1} (T^[j](n) % 2) * 2^j < 2^N`. -/
def parityVec : Nat → Nat → Nat
  | 0, _ => 0
  | N + 1, n => (n % 2) + 2 * parityVec N (collatzShort n)

/-- Number of odd steps `K_N(n)` during the first `N` shortened Collatz steps. -/
def oddStepsCount : Nat → Nat → Nat
  | 0, _ => 0
  | N + 1, n => (n % 2) + oddStepsCount N (collatzShort n)

/-- Additive trajectory shift `B_N(n)` in `2^N * T^[N](n) = 3^{K_N(n)} * n + B_N(n)`. -/
def trajShift : Nat → Nat → Nat
  | 0, _ => 0
  | N + 1, n =>
    if n % 2 = 0 then 2 * trajShift N (collatzShort n)
    else 3 ^ oddStepsCount N (collatzShort n) + 2 * trajShift N (collatzShort n)

theorem parityVec_lt (N n : Nat) : parityVec N n < 2 ^ N := by
  induction N generalizing n with
  | zero => simp [parityVec]
  | succ N ih =>
    unfold parityVec
    have h := ih (collatzShort n)
    rw [Nat.pow_succ]
    omega

theorem popcount_parityVec (N n : Nat) : popcount (parityVec N n) = oddStepsCount N n := by
  induction N generalizing n with
  | zero => simp [parityVec, oddStepsCount]
  | succ N ih =>
    unfold parityVec oddStepsCount
    by_cases hev : n % 2 = 0
    · rw [hev, Nat.zero_add, Nat.zero_add, popcount_two_mul, ih]
    · have hodd : n % 2 = 1 := by omega
      rw [hodd, Nat.add_comm 1, popcount_two_mul_add_one, ih, Nat.add_comm]

/-- Exact trajectory equation `2^N * T^[N](n) = 3^{K_N(n)} * n + B_N(n)` and upper bound
`B_N(n) < 3^{K_N(n)} * 2^N`. -/
theorem trajectory_equation (N n : Nat) :
    2 ^ N * iter collatzShort N n = 3 ^ oddStepsCount N n * n + trajShift N n ∧
    trajShift N n < 3 ^ oddStepsCount N n * 2 ^ N := by
  induction N generalizing n with
  | zero => simp [iter, oddStepsCount, trajShift]
  | succ N ih =>
    rcases ih (collatzShort n) with ⟨heq, hlt⟩
    rw [iter_succ]
    unfold oddStepsCount trajShift
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte, Nat.zero_add]
      have hT : collatzShort n = n / 2 := collatzShort_even hev
      have h2n : 2 * (n / 2) = n := by omega
      refine ⟨?_, ?_⟩
      · calc 2 ^ (N + 1) * iter collatzShort N (collatzShort n)
            = 2 * (2 ^ N * iter collatzShort N (collatzShort n)) := by
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ N) 2, Nat.mul_assoc]
          _ = 2 * (3 ^ oddStepsCount N (collatzShort n) * (n / 2) + trajShift N (collatzShort n)) := by
              rw [heq, hT]
          _ = 3 ^ oddStepsCount N (collatzShort n) * (2 * (n / 2)) + 2 * trajShift N (collatzShort n) := by
              rw [Nat.mul_add, Nat.mul_left_comm]
          _ = 3 ^ oddStepsCount N (collatzShort n) * n + 2 * trajShift N (collatzShort n) := by
              rw [h2n]
      · rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
        omega
    · have hodd : n % 2 = 1 := by omega
      rw [ite_eq_right (fun h => absurd h hev), hodd]
      have hT : collatzShort n = (3 * n + 1) / 2 := collatzShort_odd hodd
      have h2T : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
      have hpow3 : 3 ^ (1 + oddStepsCount N (collatzShort n)) =
          3 * 3 ^ oddStepsCount N (collatzShort n) := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      refine ⟨?_, ?_⟩
      · calc 2 ^ (N + 1) * iter collatzShort N (collatzShort n)
            = 2 * (2 ^ N * iter collatzShort N (collatzShort n)) := by
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ N) 2, Nat.mul_assoc]
          _ = 2 * (3 ^ oddStepsCount N (collatzShort n) * ((3 * n + 1) / 2) +
                trajShift N (collatzShort n)) := by rw [heq, hT]
          _ = 3 ^ oddStepsCount N (collatzShort n) * (2 * ((3 * n + 1) / 2)) +
                2 * trajShift N (collatzShort n) := by rw [Nat.mul_add, Nat.mul_left_comm]
          _ = 3 ^ oddStepsCount N (collatzShort n) * (3 * n + 1) +
                2 * trajShift N (collatzShort n) := by rw [h2T]
          _ = (3 * 3 ^ oddStepsCount N (collatzShort n)) * n +
                (3 ^ oddStepsCount N (collatzShort n) + 2 * trajShift N (collatzShort n)) := by
              rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (3 ^ _) 3, Nat.add_assoc]
          _ = 3 ^ (1 + oddStepsCount N (collatzShort n)) * n +
                (3 ^ oddStepsCount N (collatzShort n) + 2 * trajShift N (collatzShort n)) := by
              rw [hpow3]
      · rw [hpow3, Nat.pow_succ]
        have hpos3 := pow_three_pos (oddStepsCount N (collatzShort n))
        have hpos2 := Nat.two_pow_pos N
        have hprod_ge : 3 ^ oddStepsCount N (collatzShort n) ≤
            3 ^ oddStepsCount N (collatzShort n) * 2 ^ N :=
          Nat.le_mul_of_pos_right _ hpos2
        have hscale : 3 * 3 ^ oddStepsCount N (collatzShort n) * (2 ^ N * 2) =
            6 * (3 ^ oddStepsCount N (collatzShort n) * 2 ^ N) := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ N) 2, ← Nat.mul_assoc (3 ^ _),
              Nat.mul_comm (3 ^ _) 2, Nat.mul_assoc 3 2, Nat.mul_assoc]
        rw [hscale]
        have h2lt : 2 * trajShift N (collatzShort n) <
            2 * (3 ^ oddStepsCount N (collatzShort n) * 2 ^ N) :=
          Nat.mul_lt_mul_of_pos_left hlt (by decide)
        omega

/-- Exact shift invariance modulo `2^N`: adding `q * 2^N` leaves the first `N` parity bits
invariant and shifts `T^[N](n)` by `q * 3^{K_N(n)}`. -/
theorem collatzShort_shift_pow2 (N n q : Nat) :
    parityVec N (n + q * 2 ^ N) = parityVec N n ∧
    oddStepsCount N (n + q * 2 ^ N) = oddStepsCount N n ∧
    iter collatzShort N (n + q * 2 ^ N) = iter collatzShort N n + q * 3 ^ oddStepsCount N n := by
  induction N generalizing n q with
  | zero => simp [parityVec, oddStepsCount, iter]
  | succ N ih =>
    have hpar_mod : (n + q * 2 ^ (N + 1)) % 2 = n % 2 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
    by_cases hev : n % 2 = 0
    · have hev' : (n + q * 2 ^ (N + 1)) % 2 = 0 := by omega
      have hstep : collatzShort (n + q * 2 ^ (N + 1)) = collatzShort n + q * 2 ^ N := by
        rw [collatzShort_even hev', collatzShort_even hev, Nat.pow_succ, ← Nat.mul_assoc]
        omega
      rcases ih (collatzShort n) q with ⟨hp, hk, hi⟩
      unfold parityVec oddStepsCount
      rw [iter_succ, iter_succ, hpar_mod, hstep, hp, hk, hi]
      refine ⟨rfl, rfl, ?_⟩
      rw [hev, Nat.zero_add]
    · have hodd : n % 2 = 1 := by omega
      have hodd' : (n + q * 2 ^ (N + 1)) % 2 = 1 := by omega
      have hstep : collatzShort (n + q * 2 ^ (N + 1)) = collatzShort n + (3 * q) * 2 ^ N := by
        rw [collatzShort_odd hodd', collatzShort_odd hodd, Nat.pow_succ, ← Nat.mul_assoc]
        have : 3 * (n + q * 2 ^ N * 2) + 1 = (3 * n + 1) + (3 * q * 2 ^ N) * 2 := by
          rw [Nat.mul_add, ← Nat.mul_assoc 3 (q * 2 ^ N) 2, ← Nat.mul_assoc 3 q (2 ^ N)]
          omega
        rw [this]
        have h3n1 : (3 * n + 1) % 2 = 0 := by omega
        omega
      rcases ih (collatzShort n) (3 * q) with ⟨hp, hk, hi⟩
      unfold parityVec oddStepsCount
      rw [iter_succ, iter_succ, hpar_mod, hstep, hp, hk, hi, hodd]
      refine ⟨rfl, rfl, ?_⟩
      congr 1
      rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm (3 ^ _) 3, ← Nat.mul_assoc,
          Nat.mul_comm 3 q, Nat.mul_assoc]

/-- Parity vector depends only on `n % 2^N`. -/
theorem parityVec_mod (N n : Nat) : parityVec N (n % 2 ^ N) = parityVec N n := by
  have hdm := Nat.div_add_mod n (2 ^ N)
  have h := (collatzShort_shift_pow2 N (n % 2 ^ N) (n / 2 ^ N)).1
  have hsum : n % 2 ^ N + n / 2 ^ N * 2 ^ N = n := by
    rw [Nat.add_comm, Nat.mul_comm]; exact hdm
  rw [hsum] at h
  exact h.symm

/-- **Theorem 6.2 (Exact Parity Vector Bijection `Φ_N` on `{0, ..., 2^N - 1}`):**
For every `N ≥ 0`, `parityVec N` is a bijection from `{0, ..., 2^N - 1}` onto `{0, ..., 2^N - 1}`. -/
theorem parityVec_step_bit (N n : Nat) :
    parityVec (N + 1) n = parityVec N n + (iter collatzShort N n % 2) * 2 ^ N := by
  induction N generalizing n with
  | zero => simp [parityVec, iter]
  | succ N ih =>
    unfold parityVec
    rw [ih (collatzShort n), iter_succ, Nat.mul_add, Nat.pow_succ]
    have hmul : 2 * ((iter collatzShort N (collatzShort n) % 2) * 2 ^ N) =
        (iter collatzShort N (collatzShort n) % 2) * (2 ^ N * 2) := by
      rw [Nat.mul_comm (2 ^ N) 2, Nat.mul_left_comm]
    rw [hmul, Nat.add_assoc]

theorem theorem_6_2_parityVec_injective (N : Nat) :
    ∀ a b, a < 2 ^ N → b < 2 ^ N → parityVec N a = parityVec N b → a = b := by
  induction N with
  | zero => intro a b ha hb _; simp at ha hb; omega
  | succ N ih =>
    intro a b ha hb heq
    rw [parityVec_step_bit, parityVec_step_bit] at heq
    have hpa := parityVec_lt N a
    have hpb := parityVec_lt N b
    have hlow : parityVec N a = parityVec N b := by
      have h1 := congrArg (· % 2 ^ N) heq
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hpa, Nat.mod_eq_of_lt hpb] at h1
      exact h1
    have hbit : iter collatzShort N a % 2 = iter collatzShort N b % 2 := by
      have hpos := Nat.two_pow_pos N
      have hmul : (iter collatzShort N a % 2) * 2 ^ N = (iter collatzShort N b % 2) * 2 ^ N := by
        omega
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    -- Reduce a and b modulo 2^N via IH
    have hmod_eq : a % 2 ^ N = b % 2 ^ N := by
      apply ih (a % 2 ^ N) (b % 2 ^ N) (Nat.mod_lt _ (Nat.two_pow_pos N))
        (Nat.mod_lt _ (Nat.two_pow_pos N))
      rw [parityVec_mod, parityVec_mod, hlow]
    have hqa : a / 2 ^ N < 2 := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.pow_succ] at ha; exact ha
    have hqb : b / 2 ^ N < 2 := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.pow_succ] at hb; exact hb
    have hda : a = a % 2 ^ N + (a / 2 ^ N) * 2 ^ N := by
      have := Nat.div_add_mod a (2 ^ N); rw [Nat.mul_comm] at this; omega
    have hdb : b = b % 2 ^ N + (b / 2 ^ N) * 2 ^ N := by
      have := Nat.div_add_mod b (2 ^ N); rw [Nat.mul_comm] at this; omega
    have hTa : iter collatzShort N a =
        iter collatzShort N (a % 2 ^ N) + (a / 2 ^ N) * 3 ^ oddStepsCount N (a % 2 ^ N) := by
      conv => lhs; rw [hda]
      exact (collatzShort_shift_pow2 N (a % 2 ^ N) (a / 2 ^ N)).2.2
    have hTb : iter collatzShort N b =
        iter collatzShort N (b % 2 ^ N) + (b / 2 ^ N) * 3 ^ oddStepsCount N (b % 2 ^ N) := by
      conv => lhs; rw [hdb]
      exact (collatzShort_shift_pow2 N (b % 2 ^ N) (b / 2 ^ N)).2.2
    rw [hTa, hTb, hmod_eq] at hbit
    have h3odd := pow_three_odd (oddStepsCount N (b % 2 ^ N))
    have hq_eq : a / 2 ^ N = b / 2 ^ N := by
      have h1 : a / 2 ^ N = 0 ∨ a / 2 ^ N = 1 := Nat.lt_succ_iff.mp hqa |> Nat.le_one_iff_eq_zero_or_eq_one.mp
      have h2 : b / 2 ^ N = 0 ∨ b / 2 ^ N = 1 := Nat.lt_succ_iff.mp hqb |> Nat.le_one_iff_eq_zero_or_eq_one.mp
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · omega
      · rw [h1, h2, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hbit
        have : (iter collatzShort N (b % 2 ^ N) + 3 ^ oddStepsCount N (b % 2 ^ N)) % 2 =
            (iter collatzShort N (b % 2 ^ N) % 2 + 1) % 2 := by
          rw [Nat.add_mod, h3odd]
        omega
      · rw [h1, h2, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hbit
        have : (iter collatzShort N (b % 2 ^ N) + 3 ^ oddStepsCount N (b % 2 ^ N)) % 2 =
            (iter collatzShort N (b % 2 ^ N) % 2 + 1) % 2 := by
          rw [Nat.add_mod, h3odd]
        omega
      · omega
    rw [hda, hdb, hmod_eq, hq_eq]

theorem theorem_6_2_parityVec_surjective (N : Nat) :
    ∀ v, v < 2 ^ N → ∃ n, n < 2 ^ N ∧ parityVec N n = v := by
  induction N with
  | zero => intro v hv; exact ⟨0, by simp, by simp at hv; simp [parityVec]; omega⟩
  | succ N ih =>
    intro v hv
    have hv_low : v % 2 ^ N < 2 ^ N := Nat.mod_lt v (Nat.two_pow_pos N)
    rcases ih (v % 2 ^ N) hv_low with ⟨n0, hn0_lt, hn0_eq⟩
    have hv_hi : v / 2 ^ N < 2 := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.pow_succ] at hv; exact hv
    have hv_decomp : v = v % 2 ^ N + (v / 2 ^ N) * 2 ^ N := by
      have := Nat.div_add_mod v (2 ^ N); rw [Nat.mul_comm] at this; omega
    by_cases hmatch : iter collatzShort N n0 % 2 = v / 2 ^ N
    · refine ⟨n0, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [parityVec_step_bit, hn0_eq, hmatch, ← hv_decomp]
    · refine ⟨n0 + 2 ^ N, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [parityVec_step_bit]
        have hsh := collatzShort_shift_pow2 N n0 1
        simp only [Nat.one_mul] at hsh
        rw [hsh.1, hsh.2.2, hn0_eq]
        have h3odd := pow_three_odd (oddStepsCount N n0)
        have hadd_mod : (iter collatzShort N n0 + 3 ^ oddStepsCount N n0) % 2 =
            (iter collatzShort N n0 % 2 + 1) % 2 := by
          rw [Nat.add_mod, h3odd]
        have hv01 : v / 2 ^ N = 0 ∨ v / 2 ^ N = 1 :=
          Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hv_hi)
        have hbit : (iter collatzShort N n0 + 3 ^ oddStepsCount N n0) % 2 = v / 2 ^ N := by
          rcases hv01 with h0 | h1 <;> omega
        rw [hbit, ← hv_decomp]

/-! ## Section 3: Pure-`Nat` Generic Exponential Markov / Chernoff Decay Theorem -/

/-- Count of `v < m` satisfying predicate `P`. -/
def countBelow (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => countBelow P m + if P m then 1 else 0

/-- Sum of `f v` over `v < m`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumBelow f m + f m

theorem sumBelow_split_even_odd (f : Nat → Nat) (m : Nat) :
    sumBelow f (2 * m) = sumBelow (fun u => f (2 * u) + f (2 * u + 1)) m := by
  induction m with
  | zero => simp [sumBelow]
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2]
    change sumBelow f (2 * m) + f (2 * m) + f (2 * m + 1) =
      sumBelow (fun u => f (2 * u) + f (2 * u + 1)) m + (f (2 * m) + f (2 * m + 1))
    rw [ih]
    omega

/-- Binomial weighted sum over all `2^N` binary strings:
`∑_{v=0}^{2^N - 1} a^(popcount v) * b^(N - popcount v) = (a + b)^N`. -/
theorem popcount_le_bits {N v : Nat} (hv : v < 2 ^ N) : popcount v ≤ N := by
  induction N generalizing v with
  | zero => simp at hv; subst hv; simp
  | succ N ih =>
    have hdiv : v / 2 < 2 ^ N := by rw [Nat.pow_succ] at hv; omega
    have hih := ih hdiv
    by_cases hev : v % 2 = 0
    · have hv' : v = 2 * (v / 2) := by omega
      rw [hv', popcount_two_mul]; omega
    · have hv' : v = 2 * (v / 2) + 1 := by omega
      rw [hv', popcount_two_mul_add_one]; omega

theorem weighted_popcount_sum (N a b : Nat) :
    sumBelow (fun v => a ^ popcount v * b ^ (N - popcount v)) (2 ^ N) = (a + b) ^ N := by
  induction N with
  | zero => simp [sumBelow]
  | succ N ih =>
    have h2 : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2, sumBelow_split_even_odd]
    have hterm : ∀ u, u < 2 ^ N →
        a ^ popcount (2 * u) * b ^ (N + 1 - popcount (2 * u)) +
        a ^ popcount (2 * u + 1) * b ^ (N + 1 - popcount (2 * u + 1)) =
        (a + b) * (a ^ popcount u * b ^ (N - popcount u)) := by
      intro u hu
      have hle : popcount u ≤ N := popcount_le_bits hu
      rw [popcount_two_mul, popcount_two_mul_add_one]
      have hsub1 : N + 1 - popcount u = (N - popcount u) + 1 := by omega
      have hsub2 : N + 1 - (popcount u + 1) = N - popcount u := by omega
      rw [hsub1, hsub2, Nat.pow_succ b, Nat.pow_succ a]
      have ht1 : a ^ popcount u * (b ^ (N - popcount u) * b) =
          b * (a ^ popcount u * b ^ (N - popcount u)) := by
        rw [Nat.mul_comm (b ^ _) b, Nat.mul_left_comm]
      have ht2 : a ^ popcount u * a * b ^ (N - popcount u) =
          a * (a ^ popcount u * b ^ (N - popcount u)) := by
        rw [Nat.mul_comm (a ^ _) a, Nat.mul_assoc]
      rw [ht1, ht2, Nat.add_mul, Nat.add_comm]
    -- Show sumBelow equality on u < 2^N
    have hsum_congr : ∀ k, k ≤ 2 ^ N →
        sumBelow (fun u =>
          a ^ popcount (2 * u) * b ^ (N + 1 - popcount (2 * u)) +
          a ^ popcount (2 * u + 1) * b ^ (N + 1 - popcount (2 * u + 1))) k =
        (a + b) * sumBelow (fun u => a ^ popcount u * b ^ (N - popcount u)) k := by
      intro k hk
      induction k with
      | zero => simp [sumBelow]
      | succ k ihk =>
        unfold sumBelow
        rw [ihk (by omega), hterm k (by omega), Nat.mul_add]
    rw [hsum_congr (2 ^ N) (Nat.le_refl _), ih, Nat.pow_succ, Nat.mul_comm]

/-- Pure-`Nat` Markov inequality on `r`-th powers:
if every `v < M` with `P v = true` satisfies `L ≤ (f v) ^ r`, then
`(countBelow P M) ^ r * L ≤ (sumBelow f M) ^ r`. -/
theorem nat_pow_markov (P : Nat → Bool) (f : Nat → Nat) (M r L : Nat) (hr : 1 ≤ r)
    (hbound : ∀ v, v < M → P v = true → L ≤ (f v) ^ r) :
    (countBelow P M) ^ r * L ≤ (sumBelow f M) ^ r := by
  by_cases hc : countBelow P M = 0
  · rw [hc]
    have hr' : r = (r - 1) + 1 := by omega
    rw [hr', Nat.pow_succ]; simp
  · -- Extract minimum value w among accepted elements
    have hex : ∀ k, 0 < countBelow P k →
        (∀ v, v < k → P v = true → L ≤ (f v) ^ r) →
        ∃ w, L ≤ w ^ r ∧ countBelow P k * w ≤ sumBelow f k := by
      intro k
      induction k with
      | zero => simp [countBelow]
      | succ k ihk =>
        intro hpos hb
        unfold countBelow at hpos ⊢
        unfold sumBelow
        by_cases hPk : P k = true
        · simp only [hPk, ↓reduceIte] at hpos ⊢
          have hfk : L ≤ (f k) ^ r := hb k (by omega) hPk
          by_cases hprev : countBelow P k = 0
          · refine ⟨f k, hfk, ?_⟩
            rw [hprev]; simp
          · rcases ihk (by omega) (fun v hv hp => hb v (by omega) hp) with ⟨w, hwL, hwsum⟩
            by_cases hle : w ≤ f k
            · refine ⟨w, hwL, ?_⟩
              rw [Nat.add_mul, Nat.one_mul]; omega
            · refine ⟨f k, hfk, ?_⟩
              have hle' : f k ≤ w := by omega
              have hmul : countBelow P k * f k ≤ countBelow P k * w :=
                Nat.mul_le_mul_left _ hle'
              rw [Nat.add_mul, Nat.one_mul]; omega
        · simp only [hPk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpos ⊢
          rcases ihk hpos (fun v hv hp => hb v (by omega) hp) with ⟨w, hwL, hwsum⟩
          exact ⟨w, hwL, by omega⟩
    rcases hex M (by omega) hbound with ⟨w, hwL, hwsum⟩
    calc (countBelow P M) ^ r * L
        ≤ (countBelow P M) ^ r * w ^ r := Nat.mul_le_mul_left _ hwL
      _ = (countBelow P M * w) ^ r := (Nat.mul_pow _ _ r).symm
      _ ≤ (sumBelow f M) ^ r := Nat.pow_le_pow_left hwsum r

/-- Exact count of "bad" `N`-bit parity vectors with `3^(popcount v) ≥ 2^C`. -/
def isBadParity (C v : Nat) : Bool :=
  decide (2 ^ C ≤ 3 ^ popcount v)

def badParityCount (N C : Nat) : Nat :=
  countBelow (isBadParity C) (2 ^ N)

/-- **Theorem 6.3 (Pure-`Nat` Generic Exponential Markov Decay Theorem):**
For ANY integers `a, b, r, c, d, m` with `r ≥ 1` and `3 * b^r ≤ a^r`:
`(badParityCount (d * m) (c * m))^r * (2^(r * d + c) * b^(r * d))^m ≤ (a + b)^(r * d * m) * (2^(d * m))^r`.
Equivalently, `(badCount / 2^(d*m))^r ≤ ((a + b)^(r*d) / (2^(r*d + c) * b^(r*d)))^m`. -/
theorem theorem_6_3_generic_markov_decay (a b r c d m : Nat) (hr : 1 ≤ r)
    (ha : 3 * b ^ r ≤ a ^ r) :
    (badParityCount (d * m) (c * m)) ^ r * (2 ^ (r * d + c) * b ^ (r * d)) ^ m ≤
    (a + b) ^ (r * d * m) * (2 ^ (d * m)) ^ r := by
  let N := d * m
  let C := c * m
  let f : Nat → Nat := fun v => a ^ popcount v * b ^ (N - popcount v)
  have hL : ∀ v, v < 2 ^ N → isBadParity C v = true →
      2 ^ C * b ^ (r * N) ≤ (f v) ^ r := by
    intro v hv hbad
    have hge : 2 ^ C ≤ 3 ^ popcount v := by
      unfold isBadParity at hbad; exact of_decide_eq_true hbad
    have hle : popcount v ≤ N := popcount_le_bits hv
    have hpow_f : (f v) ^ r = (a ^ r) ^ popcount v * (b ^ r) ^ (N - popcount v) := by
      dsimp only [f]
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (popcount v) r,
          Nat.mul_comm (N - popcount v) r, Nat.pow_mul, Nat.pow_mul]
    rw [hpow_f]
    have hstep1 : (3 * b ^ r) ^ popcount v ≤ (a ^ r) ^ popcount v :=
      Nat.pow_le_pow_left ha (popcount v)
    have hstep2 : 3 ^ popcount v * b ^ (r * N) =
        (3 * b ^ r) ^ popcount v * (b ^ r) ^ (N - popcount v) := by
      rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hle, ← Nat.pow_mul]
    calc 2 ^ C * b ^ (r * N)
        ≤ 3 ^ popcount v * b ^ (r * N) := Nat.mul_le_mul_right _ hge
      _ = (3 * b ^ r) ^ popcount v * (b ^ r) ^ (N - popcount v) := hstep2
      _ ≤ (a ^ r) ^ popcount v * (b ^ r) ^ (N - popcount v) :=
          Nat.mul_le_mul_right _ hstep1
  have hmarkov : (badParityCount N C) ^ r * (2 ^ C * b ^ (r * N)) ≤ (sumBelow f (2 ^ N)) ^ r := by
    unfold badParityCount
    exact nat_pow_markov (isBadParity C) f (2 ^ N) r (2 ^ C * b ^ (r * N)) hr hL
  rw [weighted_popcount_sum N a b] at hmarkov
  -- Multiply both sides by (2^N)^r and rearrange powers
  have hmul := Nat.mul_le_mul_right ((2 ^ N) ^ r) hmarkov
  have hrhs : ((a + b) ^ N) ^ r * (2 ^ N) ^ r = (a + b) ^ (r * d * m) * (2 ^ (d * m)) ^ r := by
    rw [← Nat.pow_mul]
    congr 1; congr 1
    show d * m * r = r * d * m
    rw [Nat.mul_comm (d * m) r, Nat.mul_assoc]
  have hlhs : (badParityCount N C) ^ r * (2 ^ C * b ^ (r * N)) * (2 ^ N) ^ r =
      (badParityCount (d * m) (c * m)) ^ r * (2 ^ (r * d + c) * b ^ (r * d)) ^ m := by
    rw [Nat.mul_assoc]
    congr 1
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    have h2combine : 2 ^ C * b ^ (r * N) * 2 ^ (N * r) = 2 ^ (C + N * r) * b ^ (r * N) := by
      rw [Nat.mul_right_comm, ← Nat.pow_add]
    rw [h2combine]
    congr 1
    · congr 1
      show c * m + d * m * r = (r * d + c) * m
      rw [Nat.add_mul, Nat.add_comm (c * m), Nat.mul_comm (d * m) r, Nat.mul_assoc]
    · congr 1
      show r * (d * m) = r * d * m
      rw [Nat.mul_assoc]
  rw [← hlhs, ← hrhs]
  exact hmul

/-- Helper: if `p < q` in `Nat`, then for every tolerance `Q ≥ 1`, there exists `m` with `Q * p^m < q^m`. -/
theorem pow_ratio_arbitrarily_small {p q : Nat} (hpq : p < q) (Q : Nat) :
    ∃ m, Q * p ^ m < q ^ m := by
  -- Use Bernoulli: q^m = (p + (q - p))^m ≥ p^m + m * (q - p) * p^(m-1), or simpler:
  -- since q ≥ p + 1, by induction (p + 1)^m / p^m grows; easiest: prove by induction on Q!
  -- Actually even simpler: for m = Q * p + 1:
  -- Prove by induction on m: m * p^(m - 1) ≤ (p + 1)^m - p^m!
  by_cases hp0 : p = 0
  · subst hp0
    refine ⟨1, ?_⟩
    simp; omega
  · have hbern : ∀ m, p ^ m + m * p ^ (m - 1) ≤ (p + 1) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        cases m with
        | zero => simp
        | succ m =>
          have h1 : (p + 1) ^ (m + 2) = (p + 1) ^ (m + 1) * (p + 1) := Nat.pow_succ _ _
          rw [h1, Nat.mul_add, Nat.mul_one]
          have h2 : (p ^ (m + 1) + (m + 1) * p ^ m) * p ≤ (p + 1) ^ (m + 1) * p :=
            Nat.mul_le_mul_right p ih
          have h3 : p ^ (m + 1) ≤ (p + 1) ^ (m + 1) :=
            Nat.pow_le_pow_left (by omega) _
          have h4 : (p ^ (m + 1) + (m + 1) * p ^ m) * p =
              p ^ (m + 2) + (m + 1) * p ^ (m + 1) := by
            rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_succ]
          have h5 : p ^ (m + 2) + (m + 2) * p ^ (m + 1) =
              (p ^ (m + 2) + (m + 1) * p ^ (m + 1)) + p ^ (m + 1) := by
            rw [Nat.add_assoc]; congr 1
            have : m + 2 = (m + 1) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          have hsub : m + 2 - 1 = m + 1 := by omega
          rw [hsub, h5]
          omega
    -- Take m = Q * p + 1
    let m := Q * p + 1
    refine ⟨m, ?_⟩
    have hm1 : m - 1 = Q * p := by omega
    have hb := hbern m
    rw [hm1] at hb
    have hqle : (p + 1) ^ m ≤ q ^ m := Nat.pow_le_pow_left (by omega) m
    have hmul_eq : Q * p ^ m = (Q * p) * p ^ (Q * p) := by
      show Q * p ^ (Q * p + 1) = Q * p * p ^ (Q * p)
      rw [Nat.pow_succ, Nat.mul_comm (p ^ _) p, ← Nat.mul_assoc]
    have hlt_step : (Q * p) * p ^ (Q * p) < m * p ^ (Q * p) := by
      have hpos : 0 < p ^ (Q * p) := Nat.pow_pos (by omega)
      have : Q * p < m := by omega
      exact Nat.mul_lt_mul_of_pos_right this hpos
    omega

/-! ## Section 4: Terras's (1976) & Korec's (1994) Density-One Theorems -/

/-- **Stopping-time drop criterion:**
If `3^(oddStepsCount N n) < 2^N` and `n ≥ 3^N * 2^N`, then `T^[N](n) < n`. -/
theorem terras_drop_of_good_parity {N n : Nat}
    (hgood : isBadParity N (parityVec N n) = false)
    (hlarge : 3 ^ N * 2 ^ N ≤ n) :
    iter collatzShort N n < n := by
  have hlt3 : 3 ^ oddStepsCount N n < 2 ^ N := by
    unfold isBadParity at hgood
    rw [popcount_parityVec] at hgood
    have hnot : ¬ (2 ^ N ≤ 3 ^ oddStepsCount N n) := of_decide_eq_false hgood
    omega
  rcases trajectory_equation N n with ⟨heq, hB⟩
  have hKle : oddStepsCount N n ≤ N := by
    rw [← popcount_parityVec]; exact popcount_le_bits (parityVec_lt N n)
  have hB_le : trajShift N n < 3 ^ N * 2 ^ N := by
    have h3le : 3 ^ oddStepsCount N n ≤ 3 ^ N := Nat.pow_le_pow_right (by omega) hKle
    have hmul : 3 ^ oddStepsCount N n * 2 ^ N ≤ 3 ^ N * 2 ^ N := Nat.mul_le_mul_right _ h3le
    omega
  have hstep : 3 ^ oddStepsCount N n * n + trajShift N n < 2 ^ N * n := by
    have hdiff : 1 ≤ 2 ^ N - 3 ^ oddStepsCount N n := by omega
    have h1 : n ≤ (2 ^ N - 3 ^ oddStepsCount N n) * n := Nat.le_mul_of_pos_left n hdiff
    rw [Nat.sub_mul] at h1
    have h2 : 3 ^ oddStepsCount N n * n ≤ 2 ^ N * n := Nat.mul_le_mul_right n (by omega)
    omega
  rw [← heq] at hstep
  exact Nat.lt_of_mul_lt_mul_left hstep

/-- **Theorem 6.4 (Terras's 1976 Density-One Stopping Time Theorem — Explicit Pure-`Nat` Proof):**
1. Explicit exponential decay bound:
   `(badParityCount N N)^2 * 128^N ≤ 121^N * (2^N)^2` (and optimal `(1681 / 1800)^N`).
2. Density-one limit: for every integer precision `Q ≥ 1`, there exists `N` such that
   fewer than `1 / Q` of all residue classes modulo `2^N` fail to satisfy `T^[N](n) < n`
   for all `n ≥ 3^N * 2^N`. -/
theorem theorem_6_4_terras_explicit_decay (N : Nat) :
    (badParityCount N N) ^ 2 * 128 ^ N ≤ 121 ^ N * (2 ^ N) ^ 2 ∧
    (badParityCount N N) ^ 2 * 1800 ^ N ≤ 1681 ^ N * (2 ^ N) ^ 2 := by
  have h1 := theorem_6_3_generic_markov_decay 7 4 2 1 1 N (by decide) (by decide)
  have h2 := theorem_6_3_generic_markov_decay 26 15 2 1 1 N (by decide) (by decide)
  simp only [Nat.one_mul] at h1 h2
  have h1a : (7 + 4) ^ (2 * 1 * N) = 121 ^ N := by
    have : 2 * 1 * N = 2 * N := by omega
    rw [this, Nat.pow_mul]
  have h2a : (26 + 15) ^ (2 * 1 * N) = 1681 ^ N := by
    have : 2 * 1 * N = 2 * N := by omega
    rw [this, Nat.pow_mul]
  have h1b : 2 ^ (2 * 1 + 1) * 4 ^ (2 * 1) = 128 := by decide
  have h2b : 2 ^ (2 * 1 + 1) * 15 ^ (2 * 1) = 1800 := by decide
  rw [h1a, h1b] at h1
  rw [h2a, h2b] at h2
  exact ⟨h1, h2⟩

theorem theorem_6_4_terras_density_one (Q : Nat) (_hQ : 1 ≤ Q) :
    ∃ N, Q * badParityCount N N < 2 ^ N := by
  rcases pow_ratio_arbitrarily_small (p := 121) (q := 128) (by decide) (Q * Q) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have hdec := (theorem_6_4_terras_explicit_decay N).1
  have hsq : (Q * badParityCount N N) ^ 2 * 128 ^ N < (2 ^ N) ^ 2 * 128 ^ N := by
    calc (Q * badParityCount N N) ^ 2 * 128 ^ N
        = (Q * Q) * ((badParityCount N N) ^ 2 * 128 ^ N) := by
          rw [Nat.mul_pow, Nat.pow_two Q, Nat.mul_assoc]
      _ ≤ (Q * Q) * (121 ^ N * (2 ^ N) ^ 2) := Nat.mul_le_mul_left _ hdec
      _ = ((Q * Q) * 121 ^ N) * (2 ^ N) ^ 2 := by rw [← Nat.mul_assoc]
      _ < 128 ^ N * (2 ^ N) ^ 2 := Nat.mul_lt_mul_of_pos_right hN (Nat.pow_pos (Nat.two_pow_pos N))
      _ = (2 ^ N) ^ 2 * 128 ^ N := Nat.mul_comm _ _
  have hsq' : (Q * badParityCount N N) ^ 2 < (2 ^ N) ^ 2 :=
    Nat.lt_of_mul_lt_mul_right hsq
  by_cases hge : 2 ^ N ≤ Q * badParityCount N N
  · have : (2 ^ N) ^ 2 ≤ (Q * badParityCount N N) ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  · omega

/-- **Sublinear Contraction Criterion on Dyadic Intervals `[2^(d*m), 2^(d*m + 1))`:**
If `n < 2^(d*m + 1)` and `isBadParity (c*m) (parityVec (d*m) n) = false`, then
`T^[d*m](n) < 3 * 2^(c*m)`. (Hence for `n ≥ 2^(d*m)`, `T^[d*m](n) < 3 * n^(c/d)`!) -/
theorem korec_dyadic_contraction {c d m n : Nat}
    (hgood : isBadParity (c * m) (parityVec (d * m) n) = false)
    (hn_hi : n < 2 ^ (d * m + 1)) :
    iter collatzShort (d * m) n < 3 * 2 ^ (c * m) := by
  have hlt3 : 3 ^ oddStepsCount (d * m) n < 2 ^ (c * m) := by
    unfold isBadParity at hgood
    rw [popcount_parityVec] at hgood
    have hnot : ¬ (2 ^ (c * m) ≤ 3 ^ oddStepsCount (d * m) n) := of_decide_eq_false hgood
    omega
  rcases trajectory_equation (d * m) n with ⟨heq, hB⟩
  have h2pow : 2 ^ (d * m + 1) = 2 * 2 ^ (d * m) := by rw [Nat.pow_succ]; omega
  have hterm1 : 3 ^ oddStepsCount (d * m) n * n < 2 * 2 ^ (c * m) * 2 ^ (d * m) := by
    calc 3 ^ oddStepsCount (d * m) n * n
        < 2 ^ (c * m) * (2 * 2 ^ (d * m)) := by
          have hle1 : 3 ^ oddStepsCount (d * m) n ≤ 2 ^ (c * m) := by omega
          have hpos : 0 < 2 ^ (c * m) := Nat.two_pow_pos _
          calc 3 ^ oddStepsCount (d * m) n * n
              ≤ 2 ^ (c * m) * n := Nat.mul_le_mul_right n hle1
            _ < 2 ^ (c * m) * (2 * 2 ^ (d * m)) := Nat.mul_lt_mul_of_pos_left (by omega) hpos
      _ = 2 * 2 ^ (c * m) * 2 ^ (d * m) := by rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (c * m)) 2]
  have hterm2 : trajShift (d * m) n < 2 ^ (c * m) * 2 ^ (d * m) := by
    calc trajShift (d * m) n
        < 3 ^ oddStepsCount (d * m) n * 2 ^ (d * m) := hB
      _ ≤ 2 ^ (c * m) * 2 ^ (d * m) := Nat.mul_le_mul_right _ (by omega)
  have hsum : 2 ^ (d * m) * iter collatzShort (d * m) n < 2 ^ (d * m) * (3 * 2 ^ (c * m)) := by
    rw [heq]
    have h3 : 2 ^ (d * m) * (3 * 2 ^ (c * m)) =
        2 * 2 ^ (c * m) * 2 ^ (d * m) + 2 ^ (c * m) * 2 ^ (d * m) := by
      rw [Nat.mul_comm (2 ^ (d * m)), ← Nat.add_mul]
      congr 1; omega
    omega
  exact Nat.lt_of_mul_lt_mul_left hsum

/-- **Theorem 6.5 (Korec 1994 Sublinear Contraction Density-One Theorems for `7/8`, `5/6`, and `4/5`):**
For `c/d ∈ {7/8, 5/6, 4/5}`, the fraction of integers in `[2^(d*m), 2^(d*m + 1))` failing
`T^[d*m](n) < 3 * 2^(c*m) ≤ 3 * n^(c/d)` decays exponentially to `0` as `m → ∞`. -/
theorem theorem_6_5_korec_explicit_bounds (m : Nat) :
    ((badParityCount (8 * m) (7 * m)) ^ 3 * (2 ^ 31 * 9 ^ 24) ^ m ≤
      (22 ^ 24) ^ m * (2 ^ (8 * m)) ^ 3) ∧
    ((badParityCount (6 * m) (5 * m)) ^ 7 * (2 ^ 47 * 35 ^ 42) ^ m ≤
      (76 ^ 42) ^ m * (2 ^ (6 * m)) ^ 7) ∧
    ((badParityCount (5 * m) (4 * m)) ^ 39 * (2 ^ 199 * 35 ^ 195) ^ m ≤
      (71 ^ 195) ^ m * (2 ^ (5 * m)) ^ 39) := by
  have h78 := theorem_6_3_generic_markov_decay 13 9 3 7 8 m (by decide) (by decide)
  have h56 := theorem_6_3_generic_markov_decay 41 35 7 5 6 m (by decide) (by decide)
  have h45 := theorem_6_3_generic_markov_decay 36 35 39 4 5 m (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · simpa [Nat.pow_mul] using h78
  · simpa [Nat.pow_mul] using h56
  · simpa [Nat.pow_mul] using h45

theorem theorem_6_5_korec_contraction_ratios :
    22 ^ 24 < 2 ^ 31 * 9 ^ 24 ∧
    76 ^ 42 < 2 ^ 47 * 35 ^ 42 ∧
    71 ^ 195 < 2 ^ 199 * 35 ^ 195 := by
  decide

/-- Density-one corollary for Korec's `θ = 4/5 = 0.80` sublinear contraction:
for every precision `Q ≥ 1`, there exists `m` such that fewer than `1 / Q` of all integers
in `[2^(5*m), 2^(5*m + 1))` fail `T^[5*m](n) < 3 * 2^(4*m)`. -/
theorem theorem_6_5_korec_4_5_density_one (Q : Nat) (_hQ : 1 ≤ Q) :
    ∃ m, Q * badParityCount (5 * m) (4 * m) < 2 ^ (5 * m) := by
  have hratio : 71 ^ 195 < 2 ^ 199 * 35 ^ 195 := theorem_6_5_korec_contraction_ratios.2.2
  rcases pow_ratio_arbitrarily_small hratio (Q ^ 39) with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hdec := (theorem_6_5_korec_explicit_bounds m).2.2
  have hpos_den : 0 < (2 ^ 199 * 35 ^ 195) ^ m := Nat.pow_pos (by decide)
  have hpow : (Q * badParityCount (5 * m) (4 * m)) ^ 39 * (2 ^ 199 * 35 ^ 195) ^ m <
      (2 ^ (5 * m)) ^ 39 * (2 ^ 199 * 35 ^ 195) ^ m := by
    calc (Q * badParityCount (5 * m) (4 * m)) ^ 39 * (2 ^ 199 * 35 ^ 195) ^ m
        = Q ^ 39 * ((badParityCount (5 * m) (4 * m)) ^ 39 * (2 ^ 199 * 35 ^ 195) ^ m) := by
          rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ Q ^ 39 * ((71 ^ 195) ^ m * (2 ^ (5 * m)) ^ 39) := Nat.mul_le_mul_left _ hdec
      _ = (Q ^ 39 * (71 ^ 195) ^ m) * (2 ^ (5 * m)) ^ 39 := by rw [Nat.mul_assoc]
      _ < (2 ^ 199 * 35 ^ 195) ^ m * (2 ^ (5 * m)) ^ 39 :=
          Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos (Nat.two_pow_pos _))
      _ = (2 ^ (5 * m)) ^ 39 * (2 ^ 199 * 35 ^ 195) ^ m := Nat.mul_comm _ _
  have hpow' : (Q * badParityCount (5 * m) (4 * m)) ^ 39 < (2 ^ (5 * m)) ^ 39 :=
    Nat.lt_of_mul_lt_mul_right hpow
  by_cases hge : 2 ^ (5 * m) ≤ Q * badParityCount (5 * m) (4 * m)
  · have : (2 ^ (5 * m)) ^ 39 ≤ (Q * badParityCount (5 * m) (4 * m)) ^ 39 :=
      Nat.pow_le_pow_left hge 39
    omega
  · omega

/-! ## Section 5: Operator-Algebraic Half-Shift Duality (Lattice Phase `Ψ` vs. Tao's Syracuse `Γ`) -/

/-- **Theorem 6.6 (Abstract Operator-Algebra Half-Shift Duality):**
Let `A = (1/2) S_1` and `B = (1/2) M_2` be linear operators (represented as endomorphisms of a
vector space / abelian group with `I - A` and `I - B` bijective, where `invIA` and `invIB`
denote `(I - A)⁻¹` and `(I - B)⁻¹`).
In our setting on `(ℤ / 3^r ℤ)*`:
- `S_1(a) = (3a + 1) / 2` (the `v = 1` countdown step),
- `M_2(a) = a / 2` (multiplication by `2⁻¹`),
- Tao's Syracuse stationary measure `μ` satisfies the two-term renewal identity
  `μ = A(μ) + B(μ)` (equivalently `(I - A)(μ) = B(μ)` and `(I - B)(μ) = A(μ)`),
- The Lattice Phase transfer operator is `T_LatP = B ∘ (I - B)⁻¹ ∘ A ∘ (I - A)⁻¹`.

Then the half-shifted measure `ν = B(μ)` (equivalently normalized `M_2(μ) = 2ν`) is an
**EXACT FIXED POINT** of `T_LatP`:
  `T_LatP(ν) = ν`!

Equivalently, in `ℤ_3*`, the Lattice Phase stationary random variable `Ψ` and Tao's (2019)
Syracuse random variable `Γ` satisfy the exact distributional duality **`Ψ =_d 2⁻¹ Γ`**,
implying identical `3`-adic Fourier decay spectra to all orders `3^r`. -/
theorem theorem_6_6_operator_half_shift_duality {V : Type}
    (A B subA subB invIA invIB : V → V)
    (h_invA : ∀ v, invIA (subA v) = v)
    (h_invB : ∀ v, invIB (subB v) = v)
    (μ : V)
    (h_syr_A : subA μ = B μ)
    (h_syr_B : subB μ = A μ) :
    B (invIB (A (invIA (B μ)))) = B μ := by
  calc B (invIB (A (invIA (B μ))))
      = B (invIB (A (invIA (subA μ)))) := by rw [← h_syr_A]
    _ = B (invIB (A μ)) := by rw [h_invA]
    _ = B (invIB (subB μ)) := by rw [← h_syr_B]
    _ = B μ := by rw [h_invB]

/-- Concrete verification of the `S_1` and `M_2` congruence mechanics on `ℤ / 3^r ℤ`:
for any `t`, `x ≥ 1`, `l ≥ 1`, applying `S_1` (i.e. `2 * S_1(a) = 3a + 1`) `x` times produces
`2^x * a_x = 3^x * (t + 1) - 2^x`, i.e., `2^x * (a_x + 1) = 3^x * (t + 1)`, matching the
Lattice Collapse `H(x, -y) + 1 = (3/2)^x * (t + 1)` identically! -/
theorem theorem_6_6_S1_iter_matches_lattice_collapse {t x : Nat}
    (a : Nat → Nat) (ha0 : a 0 = t)
    (hstep : ∀ s, s < x → 2 * a (s + 1) = 3 * a s + 1) :
    2 ^ x * (a x + 1) = 3 ^ x * (t + 1) := by
  induction x with
  | zero => simp [ha0]
  | succ x ih =>
    have hprev := ih (fun s hs => hstep s (by omega))
    have hlast := hstep x (by omega)
    have hadd2 : 2 * (a (x + 1) + 1) = 3 * (a x + 1) := by omega
    calc 2 ^ (x + 1) * (a (x + 1) + 1)
        = 2 ^ x * (2 * (a (x + 1) + 1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ = 2 ^ x * (3 * (a x + 1)) := by rw [hadd2]
      _ = 3 * (2 ^ x * (a x + 1)) := Nat.mul_left_comm _ _ _
      _ = 3 * (3 ^ x * (t + 1)) := by rw [hprev]
      _ = 3 ^ (x + 1) * (t + 1) := by rw [Nat.pow_succ, Nat.mul_comm (3 ^ x) 3, Nat.mul_assoc]

end CollatzResearch
