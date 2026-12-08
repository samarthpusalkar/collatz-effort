import CollatzResearch.Basic
import CollatzResearch.Doc01Lattice
import CollatzResearch.Doc03StructuralDynamics
import CollatzResearch.Doc06LatticePhaseErgodicity

/-!
# Monograph 8: 2-Adic Logarithmic Stabilization, Elementary `ω(3^s)` Bounds & Divergent-Orbit Dual Recurrence

Formal Lean 4 proofs of:
- **Theorem 8.1**: Exact Post-Decay Quadratic Recurrence `X_{a+1} = X_a + 2^(a+1) * X_a^2`
  for `X_a = oddPart(3^(2^a * u) - 1)`, exact 2-adic Cauchy stabilization
  `X_{a+d} ≡ X_a (mod 2^(a+1))` (converging to `(u/4) * log_2(3)` in `ℤ_2`),
  exact Mod-4 characterization `X_a ≡ u (mod 4)`, and Mersenne-power Mod-16 lock
  `X_a(1) ≡ 13 (mod 16)` forcing `rk = 1` and `τ_2 = 3` for all `a ≥ 3`.
- **Theorem 8.2**: Elementary lower bounds on `ω(3^s)` (OEIS A011754):
  `ω(3^s) ≥ 2` (`s ≥ 1`), Gersonides's 1343 Theorem `3^s ≠ 2^a + 1` (`s ≥ 3`) giving
  `ω(3^s) ≥ 3` (`s ≥ 3`), and `ω(3^s) ≥ 4` for every odd `s ≥ 3`.
- **Theorem 8.3**: The Divergent-Orbit Exact Dual `3Δ - 1` Recurrence and Strict `Δ_N > 1`
  Barrier Theorem (proved in pure `Nat` via Theorem 1.3(3)), plus peak amplification `Δ_N > 2^l`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace CollatzResearch

/-! ## Section 1: Exact Post-Decay Quadratic Recurrence & 2-Adic Logarithmic Stabilization -/

/-- Post-decay odd state `X_a(u) = (3^(2^a * u) - 1) / 2^(a + 2)` for `a ≥ 1`, odd `u`. -/
def postDecayOdd (a u : Nat) : Nat :=
  (3 ^ (2 ^ a * u) - 1) / 2 ^ (a + 2)

theorem postDecayOdd_eq_oddPart {a u : Nat} (ha : 1 ≤ a) (hu : u % 2 = 1) :
    v2 (3 ^ (2 ^ a * u) - 1) = a + 2 ∧
    oddPart (3 ^ (2 ^ a * u) - 1) = postDecayOdd a u ∧
    2 ^ (a + 2) * postDecayOdd a u = 3 ^ (2 ^ a * u) - 1 ∧
    postDecayOdd a u % 2 = 1 := by
  have hu_pos : 0 < u := by omega
  have h2a_ev : (2 ^ a * u) % 2 = 0 := by
    have : a = (a - 1) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_right_comm]; omega
  have hge2 : 2 ≤ 2 ^ a * u := by
    have h1 : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    calc 2 ≤ 2 ^ a := h1
      _ ≤ 2 ^ a * u := Nat.le_mul_of_pos_right _ hu_pos
  have hv_k : v2 (2 ^ a * u) = a := by
    rw [v2_pow_two_mul a hu_pos, v2_odd hu]; omega
  have hv : v2 (3 ^ (2 ^ a * u) - 1) = a + 2 := by
    rw [v2_three_pow_even_k hge2 h2a_ev, hv_k]
  have hodd_eq : oddPart (3 ^ (2 ^ a * u) - 1) = postDecayOdd a u := by
    unfold oddPart postDecayOdd; rw [hv]
  have hmul : 2 ^ (a + 2) * postDecayOdd a u = 3 ^ (2 ^ a * u) - 1 := by
    rw [← hv, ← hodd_eq]; exact pow_v2_mul_oddPart _
  have hsub_pos : 0 < 3 ^ (2 ^ a * u) - 1 := by
    have : 9 ≤ 3 ^ (2 ^ a * u) := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ (2 ^ a * u) := Nat.pow_le_pow_right (by omega) hge2
    omega
  have hodd_val : postDecayOdd a u % 2 = 1 := by
    rw [← hodd_eq]; exact oddPart_odd hsub_pos
  exact ⟨hv, hodd_eq, hmul, hodd_val⟩

/-- **Theorem 8.1(a) (Exact Post-Decay Quadratic Recurrence):**
For EVERY `a ≥ 1` and EVERY odd `u`,
`X_{a+1}(u) = X_a(u) + 2^(a + 1) * (X_a(u))^2`. -/
theorem theorem_8_1_quadratic_recurrence {a u : Nat} (ha : 1 ≤ a) (hu : u % 2 = 1) :
    postDecayOdd (a + 1) u = postDecayOdd a u + 2 ^ (a + 1) * (postDecayOdd a u) ^ 2 := by
  have hmul_a := (postDecayOdd_eq_oddPart ha hu).2.2.1
  have hmul_a1 := (postDecayOdd_eq_oddPart (a := a + 1) (by omega) hu).2.2.1
  have h3a : 3 ^ (2 ^ a * u) = 2 ^ (a + 2) * postDecayOdd a u + 1 := by
    have hpos := pow_three_pos (2 ^ a * u); omega
  have hpow_double : 3 ^ (2 ^ (a + 1) * u) = 3 ^ (2 ^ a * u) * 3 ^ (2 ^ a * u) := by
    rw [← Nat.pow_add]; congr 1
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]; omega
  -- Expand (2^(a+2)*X + 1)^2 - 1 = 2^(a+3)*X + 2^(2a+4)*X^2 = 2^(a+3)*(X + 2^(a+1)*X^2)
  have hsq : 3 ^ (2 ^ (a + 1) * u) - 1 =
      2 ^ (a + 3) * (postDecayOdd a u + 2 ^ (a + 1) * (postDecayOdd a u) ^ 2) := by
    rw [hpow_double, h3a]
    let X := postDecayOdd a u
    have h1 : (2 ^ (a + 2) * X + 1) * (2 ^ (a + 2) * X + 1) - 1 =
        2 * (2 ^ (a + 2) * X) + (2 ^ (a + 2) * X) * (2 ^ (a + 2) * X) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.add_assoc]
      have : (2 ^ (a + 2) * X) * (2 ^ (a + 2) * X) + (2 ^ (a + 2) * X + (2 ^ (a + 2) * X + 1)) - 1 =
          2 * (2 ^ (a + 2) * X) + (2 ^ (a + 2) * X) * (2 ^ (a + 2) * X) := by omega
      exact this
    rw [h1]
    have ht1 : 2 * (2 ^ (a + 2) * X) = 2 ^ (a + 3) * X := by
      calc 2 * (2 ^ (a + 2) * X)
          = (2 ^ (a + 2) * 2) * X := by rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ (a + 2))]
        _ = 2 ^ ((a + 2) + 1) * X := by rw [← Nat.pow_succ]
        _ = 2 ^ (a + 3) * X := rfl
    have ht2 : (2 ^ (a + 2) * X) * (2 ^ (a + 2) * X) =
        2 ^ (a + 3) * (2 ^ (a + 1) * X ^ 2) := by
      rw [Nat.pow_two]
      have hpow : 2 ^ (a + 2) * 2 ^ (a + 2) = 2 ^ (a + 3) * 2 ^ (a + 1) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      calc (2 ^ (a + 2) * X) * (2 ^ (a + 2) * X)
          = (2 ^ (a + 2) * 2 ^ (a + 2)) * (X * X) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc X, Nat.mul_comm X (2 ^ (a + 2)),
                Nat.mul_assoc, ← Nat.mul_assoc]
        _ = (2 ^ (a + 3) * 2 ^ (a + 1)) * (X * X) := by rw [hpow]
        _ = 2 ^ (a + 3) * (2 ^ (a + 1) * (X * X)) := Nat.mul_assoc _ _ _
    rw [ht1, ht2, ← Nat.mul_add]
  have heq : 2 ^ (a + 3) * postDecayOdd (a + 1) u =
      2 ^ (a + 3) * (postDecayOdd a u + 2 ^ (a + 1) * (postDecayOdd a u) ^ 2) := by
    have : a + 1 + 2 = a + 3 := by omega
    rw [← this, hmul_a1, hsq, this]
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (a + 3)) heq

/-- **Theorem 8.1(b) (Exact 2-Adic Cauchy Stabilization):**
For ALL `a ≥ 1`, `d ≥ 0`, and odd `u`:
`X_{a + d}(u) ≡ X_a(u) (mod 2^(a + 1))`. -/
theorem theorem_8_1_2adic_cauchy {a u : Nat} (ha : 1 ≤ a) (hu : u % 2 = 1) (d : Nat) :
    postDecayOdd (a + d) u % 2 ^ (a + 1) = postDecayOdd a u % 2 ^ (a + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := theorem_8_1_quadratic_recurrence (a := a + d) (u := u) (by omega) hu
    have hpow : 2 ^ (a + d + 1) = 2 ^ (a + 1) * 2 ^ d := by
      rw [← Nat.pow_add]; congr 1; omega
    have hadd : a + (d + 1) = a + d + 1 := by omega
    rw [hadd, hstep, hpow, Nat.mul_assoc, Nat.add_mul_mod_self_left, ih]

/-- **Theorem 8.1(c) (Exact Post-Decay Mod-4 Theorem):**
For EVERY `a ≥ 1` and odd `u`, `X_a(u) % 4 = u % 4`.
Hence `rk(X_a(u)) = 1 ↔ u % 4 = 1`, and `rk(X_a(u)) ≥ 2 ↔ u % 4 = 3`. -/
theorem postDecayOdd_base_mod4 {u : Nat} (_hu : u % 2 = 1) :
    postDecayOdd 1 u % 4 = u % 4 := by
  -- Note 2^3 * X_1(u) = 9^u - 1, so X_1(u) = (9^u - 1) / 8 = ∑_{j=0}^{u-1} 9^j ≡ u (mod 4) since 9 ≡ 1 (mod 4)!
  have hgeom : ∀ m, (9 ^ m - 1) / 8 % 4 = m % 4 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have h9m_mod : (9 ^ m - 1) % 8 = 0 := by
        clear ih
        induction m with
        | zero => decide
        | succ k ihk =>
          have hpos : 1 ≤ 9 ^ k := Nat.pow_pos (by decide)
          have h1 : 9 ^ (k + 1) = 9 * 9 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [h1]; omega
      have hpos : 1 ≤ 9 ^ m := Nat.pow_pos (by decide)
      have hdiv8 : 8 * ((9 ^ m - 1) / 8) = 9 ^ m - 1 := by omega
      have hstep : (9 ^ (m + 1) - 1) / 8 = 9 * ((9 ^ m - 1) / 8) + 1 := by
        have h9s : 9 ^ (m + 1) - 1 = 8 * (9 * ((9 ^ m - 1) / 8) + 1) := by
          rw [Nat.pow_succ]; omega
        rw [h9s, Nat.mul_div_right _ (by decide)]
      rw [hstep]; omega
  have h9 : 3 ^ (2 ^ 1 * u) = 9 ^ u := by
    rw [show 2 ^ 1 * u = 2 * u by omega, Nat.pow_mul]
  unfold postDecayOdd
  rw [h9]
  exact hgeom u

theorem theorem_8_1_post_decay_mod4 {a u : Nat} (ha : 1 ≤ a) (hu : u % 2 = 1) :
    postDecayOdd a u % 4 = u % 4 := by
  have ha' : a = 1 + (a - 1) := by omega
  rw [ha']
  have hc := theorem_8_1_2adic_cauchy (a := 1) (u := u) (by omega) hu (a - 1)
  have h22 : (2 : Nat) ^ (1 + 1) = 4 := by decide
  rw [h22] at hc
  rw [hc, postDecayOdd_base_mod4 hu]

/-- **Theorem 8.1(d) (Mersenne-Power Mod-16 Lock & Universal `τ_2 = 3`):**
For EVERY `a ≥ 3` (all repunits `2^(2^a) - 1` and `2^(2^a - 1) - 1`):
1. `postDecayOdd a 1 % 16 = 13`,
2. `rk (postDecayOdd a 1) = 1`, and
3. `v2 (3 * postDecayOdd a 1 + 1) = 3`. -/
theorem theorem_8_1_mersenne_power_mod16_lock {a : Nat} (ha : 3 ≤ a) :
    postDecayOdd a 1 % 16 = 13 ∧
    rk (postDecayOdd a 1) = 1 ∧
    v2 (3 * postDecayOdd a 1 + 1) = 3 := by
  have ha' : a = 3 + (a - 3) := by omega
  have hc := theorem_8_1_2adic_cauchy (a := 3) (u := 1) (by omega) (by decide) (a - 3)
  rw [← ha'] at hc
  have h24 : (2 : Nat) ^ (3 + 1) = 16 := by decide
  rw [h24] at hc
  have hbase : postDecayOdd 3 1 % 16 = 13 := by decide
  have hm16 : postDecayOdd a 1 % 16 = 13 := by rw [hc, hbase]
  refine ⟨hm16, ?_, theorem_3_3_rk1_b2_ge2 hm16⟩
  unfold rk
  have hdecomp : postDecayOdd a 1 + 1 = 2 ^ 1 * ((postDecayOdd a 1 + 1) / 2) := by omega
  have hodd : ((postDecayOdd a 1 + 1) / 2) % 2 = 1 := by omega
  exact (v2_unique hdecomp hodd).1

/-! ## Section 2: Elementary Lower Bounds on `ω(3^s)` (OEIS A011754) & Gersonides (1343) -/

/-- `popcount n = 0 ↔ n = 0`. -/
theorem popcount_eq_zero_iff (n : Nat) : popcount n = 0 ↔ n = 0 := by
  constructor
  · intro h
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h0 : n = 0
      · exact h0
      · exfalso
        unfold popcount at h
        rw [dite_eq_right (fun h' => absurd h' h0)] at h
        have hmod : n % 2 = 0 := by omega
        have hdiv0 : popcount (n / 2) = 0 := by omega
        have hd0 := ih (n / 2) (by omega) hdiv0
        omega
  · rintro rfl; simp

/-- `popcount n = 1 ↔ ∃ a, n = 2 ^ a`. -/
theorem popcount_eq_one_iff (n : Nat) : popcount n = 1 ↔ ∃ a, n = 2 ^ a := by
  constructor
  · intro h
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h0 : n = 0
      · subst h0; simp at h
      · by_cases hev : n % 2 = 0
        · have hn : n = 2 * (n / 2) := by omega
          rw [hn, popcount_two_mul] at h
          rcases ih (n / 2) (by omega) h with ⟨a, ha⟩
          refine ⟨a + 1, ?_⟩
          rw [Nat.pow_succ, ← ha]; omega
        · have hn : n = 2 * (n / 2) + 1 := by omega
          rw [hn, popcount_two_mul_add_one] at h
          have hd0 : n / 2 = 0 := (popcount_eq_zero_iff (n / 2)).mp (by omega)
          exact ⟨0, by omega⟩
  · rintro ⟨a, rfl⟩; simp

/-- For an odd integer `n`, `popcount n = 2 ↔ ∃ a, 1 ≤ a ∧ n = 2 ^ a + 1`. -/
theorem popcount_eq_two_of_odd {n : Nat} (hodd : n % 2 = 1) :
    popcount n = 2 ↔ ∃ a, 1 ≤ a ∧ n = 2 ^ a + 1 := by
  have hsub := popcount_odd_sub_one hodd
  constructor
  · intro h
    have hp1 : popcount (n - 1) = 1 := by omega
    rcases (popcount_eq_one_iff (n - 1)).mp hp1 with ⟨a, ha⟩
    have ha1 : 1 ≤ a := by
      by_cases ha0 : a = 0
      · subst ha0; simp at ha; omega
      · omega
    exact ⟨a, ha1, by omega⟩
  · rintro ⟨a, ha1, rfl⟩
    have : popcount (2 ^ a + 1 - 1) = 1 := by simp
    omega

/-- **Theorem 8.2(a):** For every `s ≥ 1`, `popcount (3^s) ≥ 2`. -/
theorem theorem_8_2_omega_3s_ge2 {s : Nat} (hs : 1 ≤ s) : 2 ≤ popcount (3 ^ s) := by
  have hpos := pow_three_pos s
  have hne0 : popcount (3 ^ s) ≠ 0 := by
    intro h0; have := (popcount_eq_zero_iff (3 ^ s)).mp h0; omega
  have hne1 : popcount (3 ^ s) ≠ 1 := by
    intro h1
    rcases (popcount_eq_one_iff (3 ^ s)).mp h1 with ⟨a, ha⟩
    have hge3 : 3 ≤ 3 ^ s := by
      calc 3 = 3 ^ 1 := by simp
        _ ≤ 3 ^ s := Nat.pow_le_pow_right (by omega) hs
    have ha1 : 1 ≤ a := by
      by_cases ha0 : a = 0
      · subst ha0; simp at ha; omega
      · omega
    have h2ev : 2 ^ a % 2 = 0 := by
      have : a = (a - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have h3odd := pow_three_odd s
    omega
  omega

/-- **Gersonides's Theorem (1343) — Elementary 4-Line Proof:**
The Diophantine equation `3^s = 2^a + 1` has NO solutions for `s ≥ 3`. -/
theorem gersonides_three_pow_ne_pow2_add_one {s a : Nat} (hs : 3 ≤ s) :
    3 ^ s ≠ 2 ^ a + 1 := by
  intro heq
  have hge27 : 27 ≤ 3 ^ s := by
    calc 27 = 3 ^ 3 := by decide
      _ ≤ 3 ^ s := Nat.pow_le_pow_right (by omega) hs
  have ha2 : 2 ≤ a := by
    by_cases hlt : a < 2
    · have : 2 ^ a ≤ 2 := by
        have : a = 0 ∨ a = 1 := by omega
        rcases this with rfl | rfl <;> decide
      omega
    · omega
  have h2a_mod4 : 2 ^ a % 4 = 0 := by
    have : a = (a - 2) + 2 := by omega
    rw [this, Nat.pow_add]; simp
  have h3_mod4 : 3 ^ s % 4 = 1 := by omega
  -- So s must be even: s = 2m with m ≥ 2
  have hs_even : s % 2 = 0 := by
    by_cases hodd : s % 2 = 1
    · have := pow_three_mod4_odd hodd; omega
    · omega
  let m := s / 2
  have hm2 : 2 ≤ m := by omega
  have hs_eq : s = 2 * m := by omega
  -- Factor 2^a = 3^(2m) - 1 = (3^m - 1) * (3^m + 1)
  have h3m_ge9 : 9 ≤ 3 ^ m := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hm2
  have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ a := by
    have h3s : 3 ^ s = 3 ^ m * 3 ^ m := by
      rw [hs_eq, show 2 * m = m + m by omega, Nat.pow_add]
    have hexp : (3 ^ m - 1) * (3 ^ m + 1) = 3 ^ m * 3 ^ m - 1 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
      have hle : 3 ^ m ≤ 3 ^ m * 3 ^ m := Nat.le_mul_of_pos_right _ (pow_three_pos m)
      omega
    rw [hexp, ← h3s]; omega
  -- Both (3^m - 1) and (3^m + 1) divide 2^a, so both must be powers of 2!
  -- Even simpler: oddPart (3^m - 1) * oddPart (3^m + 1) = oddPart (2^a) = 1!
  have hodd_prod : oddPart (3 ^ m - 1) * oddPart (3 ^ m + 1) = 1 := by
    rw [← oddPart_mul (by omega) (by omega), hfac]
    exact (v2_unique (n := 2 ^ a) (k := a) (m := 1) (by simp) (by decide)).2
  have ho1 : oddPart (3 ^ m - 1) = 1 := by
    have hpos1 := oddPart_pos (n := 3 ^ m - 1) (by omega)
    have hpos2 := oddPart_pos (n := 3 ^ m + 1) (by omega)
    by_cases hne : oddPart (3 ^ m - 1) = 1
    · exact hne
    · have h2 : 2 ≤ oddPart (3 ^ m - 1) := by omega
      have : 2 ≤ oddPart (3 ^ m - 1) * oddPart (3 ^ m + 1) :=
        Nat.le_trans h2 (Nat.le_mul_of_pos_right _ hpos2)
      omega
  have ho2 : oddPart (3 ^ m + 1) = 1 := by rw [ho1, Nat.one_mul] at hodd_prod; exact hodd_prod
  -- So 3^m - 1 = 2^p and 3^m + 1 = 2^q with 2^q - 2^p = 2 and 2^p ≥ 8, impossible since 2^q ≥ 2 * 2^p => 2^q - 2^p ≥ 8!
  have hp : 2 ^ v2 (3 ^ m - 1) = 3 ^ m - 1 := by
    have h := pow_v2_mul_oddPart (3 ^ m - 1); rw [ho1, Nat.mul_one] at h; exact h
  have hq : 2 ^ v2 (3 ^ m + 1) = 3 ^ m + 1 := by
    have h := pow_v2_mul_oddPart (3 ^ m + 1); rw [ho2, Nat.mul_one] at h; exact h
  have hlt_exp : v2 (3 ^ m - 1) < v2 (3 ^ m + 1) := by
    by_cases hge : v2 (3 ^ m + 1) ≤ v2 (3 ^ m - 1)
    · have := Nat.pow_le_pow_right (n := 2) (by omega) hge; omega
    · omega
  have hdouble : 2 * 2 ^ v2 (3 ^ m - 1) ≤ 2 ^ v2 (3 ^ m + 1) := by
    calc 2 * 2 ^ v2 (3 ^ m - 1)
        = 2 ^ (v2 (3 ^ m - 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 ^ v2 (3 ^ m + 1) := Nat.pow_le_pow_right (by omega) hlt_exp
  omega

/-- **Theorem 8.2(b):** For every `s ≥ 3`, `popcount (3^s) ≥ 3`. -/
theorem theorem_8_2_omega_3s_ge3 {s : Nat} (hs : 3 ≤ s) : 3 ≤ popcount (3 ^ s) := by
  have hge2 := theorem_8_2_omega_3s_ge2 (by omega : 1 ≤ s)
  by_cases h2 : popcount (3 ^ s) = 2
  · exfalso
    rcases (popcount_eq_two_of_odd (pow_three_odd s)).mp h2 with ⟨a, _, ha⟩
    exact gersonides_three_pow_ne_pow2_add_one hs ha
  · omega

/-- **Theorem 8.2(c):** For every ODD `s ≥ 3`, `popcount (3^s) ≥ 4`. -/
theorem theorem_8_2_omega_3s_odd_ge4 {s : Nat} (hs : 3 ≤ s) (hodd : s % 2 = 1) :
    4 ≤ popcount (3 ^ s) := by
  have hge3 := theorem_8_2_omega_3s_ge3 hs
  by_cases h3 : popcount (3 ^ s) = 3
  · exfalso
    -- Since s is odd, 3^s ≡ 3 (mod 8), so 3^s = 8 * q + 3 = 4 * (2 * q) + 3
    have hm8 := pow_three_mod8_odd hodd
    have hsplit : 3 ^ s = (3 ^ s / 4) * 2 ^ 2 + 3 := by omega
    have hpop : popcount (3 ^ s) = popcount (3 ^ s / 4) + popcount 3 := by
      conv => lhs; rw [hsplit]
      exact popcount_disjoint_add 2 (3 ^ s / 4) 3 (by decide)
    have hp3 : popcount 3 = 2 := by
      have : (3 : Nat) = 2 ^ 2 - 1 := by decide
      rw [this, popcount_repunit]
    have hpq1 : popcount (3 ^ s / 4) = 1 := by omega
    rcases (popcount_eq_one_iff (3 ^ s / 4)).mp hpq1 with ⟨b, hb⟩
    -- Then 3^s = 2^(b + 2) + 3 => 3 ∣ 2^(b + 2), contradiction!
    have h3eq : 3 ^ s = 2 ^ (b + 2) + 3 := by
      have hpow : 2 ^ b * 2 ^ 2 = 2 ^ (b + 2) := (Nat.pow_add 2 b 2).symm
      rw [hsplit, hb, hpow]
    have h3dvd_lhs : 3 ^ s % 3 = 0 := by
      have : s = (s - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have h2not3 : ∀ n, 2 ^ n % 3 ≠ 0 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ]; omega
    have hcontra : 2 ^ (b + 2) % 3 = 0 := by omega
    exact h2not3 (b + 2) hcontra
  · omega

/-! ## Section 3: Divergent-Orbit Exact Dual `3Δ - 1` Recurrence & Strict `Δ_N > 1` Barrier Theorem -/

/-- Every positive integer `x ≥ 1` eventually reaches an even integer under `collatzShort`
(directly by Theorem 1.3(3): at step `k = rk x`, `T^[k](x) = H(k, -y)` is strictly even!). -/
theorem exists_future_even_step {x : Nat} (_hx : 1 ≤ x) :
    ∃ k, iter collatzShort k x % 2 = 0 := by
  let k := rk x
  let y := (x + 1) / 2 ^ k - 1
  have hcov : latticeVal k y = x := (theorem_1_1_lattice_coverage x k (Nat.le_refl _)).1
  have hy_ev : y % 2 = 0 := theorem_1_1_canonical_even x
  refine ⟨k, ?_⟩
  rw [← hcov, theorem_1_3_collapse_short, theorem_1_3_parity, hy_ev]

/-- Every positive integer `x ≥ 1` eventually reaches an odd integer under `collatzShort`
(at step `m = v2 x`, `T^[m](x) = oddPart x` is strictly odd!). -/
theorem exists_future_odd_step {x : Nat} (hx : 1 ≤ x) :
    ∃ m, iter collatzShort m x % 2 = 1 := by
  refine ⟨v2 x, ?_⟩
  rw [iter_collatzShort_even_halvings (v2 x) x (pow_v2_dvd x)]
  exact oddPart_odd (by omega)

/-- Every iterate `iter collatzShort N x` of a positive integer `x ≥ 1` remains strictly positive. -/
theorem iter_collatzShort_pos {x : Nat} (hx : 1 ≤ x) (N : Nat) :
    1 ≤ iter collatzShort N x := by
  induction N generalizing x with
  | zero => exact hx
  | succ N ih =>
    rw [iter_succ]
    apply ih
    unfold collatzShort
    split <;> omega

/-- Scaled residual `res_N(p, q, x) = p * 3^{K_N(x)} - q * 2^N * T^[N](x)` representing
`q * 2^N * Δ_N` where `Δ_N = (p / q) * (3^{K_N(x)} / 2^N) - T^[N](x)`. -/
def dualResidual (p q x N : Nat) : Nat :=
  p * 3 ^ oddStepsCount N x - q * 2 ^ N * iter collatzShort N x

/-- Helper: `oddStepsCount (N + 1) x = oddStepsCount N x + (iter collatzShort N x % 2)`. -/
theorem oddStepsCount_succ_right (N x : Nat) :
    oddStepsCount (N + 1) x = oddStepsCount N x + (iter collatzShort N x % 2) := by
  induction N generalizing x with
  | zero => simp [oddStepsCount, iter]
  | succ N ih =>
    unfold oddStepsCount
    rw [ih (collatzShort x), iter_succ, Nat.add_assoc]

/-- **Theorem 8.3(a) (Exact Dual `3Δ - 1` Recurrence on `dualResidual`):**
Assuming `q * 2^N * T^[N](x) < p * 3^{K_N(x)}` (i.e. `Δ_N > 0`):
- If `T^[N](x)` is EVEN: `res_{N+1} = res_N` (so `Δ_{N+1} = Δ_N / 2`).
- If `T^[N](x)` is ODD: `res_{N+1} = 3 * res_N - q * 2^N` (so `Δ_{N+1} = (3 Δ_N - 1) / 2`). -/
theorem theorem_8_3_dual_recurrence {p q x N : Nat}
    (_hpos : q * 2 ^ N * iter collatzShort N x < p * 3 ^ oddStepsCount N x) :
    (iter collatzShort N x % 2 = 0 →
      dualResidual p q x (N + 1) = dualResidual p q x N) ∧
    (iter collatzShort N x % 2 = 1 →
      dualResidual p q x (N + 1) = 3 * dualResidual p q x N - q * 2 ^ N) := by
  unfold dualResidual
  rw [oddStepsCount_succ_right, iter_succ_right]
  refine ⟨?_, ?_⟩
  · intro hev
    rw [hev, Nat.add_zero, collatzShort_even hev]
    have h2 : 2 ^ (N + 1) * (iter collatzShort N x / 2) = 2 ^ N * iter collatzShort N x := by
      rw [Nat.pow_succ, Nat.mul_assoc]
      congr 1; omega
    rw [Nat.mul_assoc q, h2, ← Nat.mul_assoc]
  · intro hodd
    rw [hodd, collatzShort_odd hodd]
    have h3 : p * 3 ^ (oddStepsCount N x + 1) = 3 * (p * 3 ^ oddStepsCount N x) := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ _) 3, Nat.mul_left_comm]
    have h2 : q * 2 ^ (N + 1) * ((3 * iter collatzShort N x + 1) / 2) =
        3 * (q * 2 ^ N * iter collatzShort N x) + q * 2 ^ N := by
      rw [Nat.pow_succ, Nat.mul_assoc q, Nat.mul_assoc (2 ^ N)]
      have hcancel : 2 * ((3 * iter collatzShort N x + 1) / 2) = 3 * iter collatzShort N x + 1 := by
        omega
      rw [hcancel, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_left_comm (2 ^ N) 3,
          Nat.mul_left_comm q 3, Nat.mul_assoc]
    rw [h3, h2, Nat.mul_sub]
    omega

/-- **Theorem 8.3(b) (Strict `Δ_N > 1` Barrier Theorem — Pure-`Nat` Proof via Theorem 1.3(3)):**
Let `x ≥ 1` and suppose a rational constant `p / q` (`q ≥ 1`) strictly dominates the entire
rescaled orbit: `q * 2^N * T^[N](x) < p * 3^{K_N(x)}` for ALL `N ≥ 0` (i.e., `Δ_N > 0` forever,
which holds for EVERY divergent orbit with `∑ 1 / T^[j](x) < ∞` whenever `p / q ≥ C(x)`).
Then for EVERY `N ≥ 0`:
**`q * 2^N < dualResidual p q x N`** (equivalently, **`Δ_N > 1` STRICTLY FOR ALL `N ≥ 0`**)! -/
theorem theorem_8_3_delta_gt_one {p q x : Nat} (hx : 1 ≤ x) (_hq : 1 ≤ q)
    (hdom : ∀ M, q * 2 ^ M * iter collatzShort M x < p * 3 ^ oddStepsCount M x)
    (N : Nat) :
    q * 2 ^ N < dualResidual p q x N := by
  -- Helper 1: once 3 * res K ≤ q * 2^K, every subsequent step M ≥ K must be even!
  have htrap : ∀ K, 3 * dualResidual p q x K ≤ q * 2 ^ K →
      ∀ j, iter collatzShort (K + j) x % 2 = 0 ∧
           3 * dualResidual p q x (K + j) ≤ q * 2 ^ (K + j) := by
    intro K hK j
    induction j with
    | zero =>
      simp only [Nat.add_zero]
      refine ⟨?_, hK⟩
      by_cases hev : iter collatzShort K x % 2 = 0
      · exact hev
      · exfalso
        have hodd : iter collatzShort K x % 2 = 1 := by omega
        have hrec := (theorem_8_3_dual_recurrence (hdom K)).2 hodd
        have hpos_next : 0 < dualResidual p q x (K + 1) := by
          unfold dualResidual; have := hdom (K + 1); omega
        omega
    | succ j ih =>
      rcases ih with ⟨hev_j, hle_j⟩
      have hrec := (theorem_8_3_dual_recurrence (hdom (K + j))).1 hev_j
      have hadd : K + (j + 1) = K + j + 1 := by omega
      have hle_next : 3 * dualResidual p q x (K + (j + 1)) ≤ q * 2 ^ (K + (j + 1)) := by
        rw [hadd, hrec, Nat.pow_succ, ← Nat.mul_assoc]
        omega
      refine ⟨?_, hle_next⟩
      by_cases hev : iter collatzShort (K + (j + 1)) x % 2 = 0
      · exact hev
      · exfalso
        have hodd : iter collatzShort (K + (j + 1)) x % 2 = 1 := by omega
        have hrec2 := (theorem_8_3_dual_recurrence (hdom (K + (j + 1)))).2 hodd
        have hpos_next : 0 < dualResidual p q x (K + (j + 1) + 1) := by
          unfold dualResidual; have := hdom (K + (j + 1) + 1); omega
        omega
  -- Helper 2: 3 * res K ≤ q * 2^K is impossible because T^[K](x) ≥ 1 must eventually hit an odd step!
  have hno_trap : ∀ K, ¬ (3 * dualResidual p q x K ≤ q * 2 ^ K) := by
    intro K hK
    have hposK : 1 ≤ iter collatzShort K x := iter_collatzShort_pos hx K
    rcases exists_future_odd_step hposK with ⟨m, hm⟩
    have hcomb : iter collatzShort (K + m) x = iter collatzShort m (iter collatzShort K x) :=
      iter_add collatzShort K m x
    have hev := (htrap K hK m).1
    rw [hcomb] at hev
    omega
  -- Helper 3: 2 * res M ≤ q * 2^M implies 3 * res (M + 1) ≤ q * 2^(M + 1), hence impossible!
  have hno_half : ∀ M, ¬ (2 * dualResidual p q x M ≤ q * 2 ^ M) := by
    intro M hM
    apply hno_trap (M + 1)
    by_cases hev : iter collatzShort M x % 2 = 0
    · have hrec := (theorem_8_3_dual_recurrence (hdom M)).1 hev
      rw [hrec, Nat.pow_succ, ← Nat.mul_assoc]
      omega
    · have hodd : iter collatzShort M x % 2 = 1 := by omega
      have hrec := (theorem_8_3_dual_recurrence (hdom M)).2 hodd
      rw [hrec, Nat.pow_succ, ← Nat.mul_assoc]
      omega
  -- Main proof by contradiction: suppose res N ≤ q * 2^N!
  by_cases hgt : q * 2 ^ N < dualResidual p q x N
  · exact hgt
  · exfalso
    have hleN : dualResidual p q x N ≤ q * 2 ^ N := by omega
    -- Wait: res j ≤ q * 2^j is preserved along ALL steps j ≥ N!
    have hpres : ∀ j, dualResidual p q x (N + j) ≤ q * 2 ^ (N + j) := by
      intro j
      induction j with
      | zero => simpa using hleN
      | succ j ih =>
        have hadd : N + (j + 1) = N + j + 1 := by omega
        rw [hadd]
        by_cases hev : iter collatzShort (N + j) x % 2 = 0
        · have hrec := (theorem_8_3_dual_recurrence (hdom (N + j))).1 hev
          rw [hrec, Nat.pow_succ, ← Nat.mul_assoc]; omega
        · have hodd : iter collatzShort (N + j) x % 2 = 1 := by omega
          have hrec := (theorem_8_3_dual_recurrence (hdom (N + j))).2 hodd
          rw [hrec, Nat.pow_succ, ← Nat.mul_assoc]; omega
    -- By Theorem 1.3(3), there exists a future even step k ≥ 0 from T^[N](x)!
    rcases exists_future_even_step (iter_collatzShort_pos hx N) with ⟨k, hk⟩
    have hcomb : iter collatzShort (N + k) x = iter collatzShort k (iter collatzShort N x) :=
      iter_add collatzShort N k x
    have hev_Nk : iter collatzShort (N + k) x % 2 = 0 := by rw [hcomb]; exact hk
    -- At step N + k + 1, the even step halves Δ, giving 2 * res (N + k + 1) ≤ q * 2^(N + k + 1)!
    have hrec := (theorem_8_3_dual_recurrence (hdom (N + k))).1 hev_Nk
    have hle_Nk := hpres k
    apply hno_half (N + k + 1)
    rw [hrec, Nat.pow_succ, ← Nat.mul_assoc]
    omega

/-- **Theorem 8.3(c) (Peak Halving Amplification `Δ_N > 2^l`):**
If `l` consecutive even steps start at index `N`, then `2^l * (q * 2^N) < dualResidual p q x N`. -/
theorem theorem_8_3_peak_amplification {p q x N l : Nat} (hx : 1 ≤ x) (hq : 1 ≤ q)
    (hdom : ∀ M, q * 2 ^ M * iter collatzShort M x < p * 3 ^ oddStepsCount M x)
    (hevens : ∀ j, j < l → iter collatzShort (N + j) x % 2 = 0) :
    2 ^ l * (q * 2 ^ N) < dualResidual p q x N := by
  have hconst : ∀ j, j ≤ l → dualResidual p q x (N + j) = dualResidual p q x N := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hadd : N + (j + 1) = N + j + 1 := by omega
      rw [hadd, (theorem_8_3_dual_recurrence (hdom (N + j))).1 (hevens j (by omega)), ih (by omega)]
  have hgt := theorem_8_3_delta_gt_one hx hq hdom (N + l)
  rw [hconst l (Nat.le_refl l), Nat.pow_add, Nat.mul_comm (2 ^ N) (2 ^ l), Nat.mul_left_comm] at hgt
  exact hgt

end CollatzResearch
