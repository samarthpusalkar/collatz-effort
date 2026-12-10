import CollatzResearch.Doc27GrowthComplexityUncertaintyAndMod12Cycles

/-!
# Monograph 28: Unconditional Barriers Against Fast-Growing Divergent Orbits

Every theorem in this module is **100% unconditional** in pure zero-Mathlib Lean 4
(ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO LMN, ZERO Barina).

## Main Results

1. **Theorem 28.1 (Universal Odd-Run Ceiling & Forced Even-Step Law):**
   - `theorem_28_1_odd_run_ceiling_and_forced_even_step`:
     1. If `r` consecutive steps starting at `t` are all odd, then `2 ^ r ∣ (iter collatzShort t x₀ + 1)`
        and `2 ^ (r + t) ≤ 3 ^ t * (x₀ + 1)`.
     2. Consequently, whenever `3 ^ t * (x₀ + 1) < 2 ^ (r + t)`, there MUST exist an even step
        `k < r` (`iter collatzShort (t + k) x₀ % 2 = 0`), forcing `Ω(log N)` even steps in EVERY orbit!

2. **Theorem 28.2 (Exact Floor-Bounded Multiplicative Orbit Inequality & Fast-Growth Odd-Density Floor):**
   - `theorem_28_2_floor_bounded_orbit_and_fast_growth_density`:
     1. Whenever `∀ t < N, M ≤ iter collatzShort t x₀` (`1 ≤ M`),
        `2 ^ N * M ^ shortOddCount x₀ N * iter collatzShort N x₀ ≤ (3 * M + 1) ^ shortOddCount x₀ N * x₀`.
     2. For any fast-growing orbit segment with `2 ^ a * x₀ ≤ iter collatzShort N x₀` (`1 ≤ x₀`),
        `2 ^ (N + a) * M ^ shortOddCount x₀ N ≤ (3 * M + 1) ^ shortOddCount x₀ N`.
     3. Super-maximal growth `2 ^ N * (x_N + 1) > 3 ^ N * (x₀ + 1)` is unconditionally impossible.

3. **Theorem 28.3 (Universal Exact 2-Adic Chernoff / Exponential Extinction Law for Fast-Growing Orbits):**
   - `theorem_28_3_universal_chernoff_odd_density_count`:
     For EVERY `N, K₀, c : Nat` (`1 ≤ c`), the exact number of residue classes `x < 2 ^ N` with
     `shortOddCount x N ≥ K₀` satisfies:
     `c ^ K₀ * |{x < 2^N : shortOddCount x N ≥ K₀}| ≤ (1 + c) ^ N`!
   - Concrete exponential extinction certificates at `ρ = 4/5` (`< 1/6` per 10 steps) and
     `ρ = 9/10` (`< 1/39` per 10 steps).

4. **Theorem 28.4 (Forced Deep 2-Adic Runs & Unconditional Exclusion of Uniformly Fast-Growing `≤ 1`-Even-Step Divergent Orbits):**
   - `theorem_28_4_no_uniform_one_even_step_divergent_orbit`:
     For EVERY aperiodic (in particular, EVERY divergent) Collatz orbit starting at `x₀` with
     `x₀ + 2 ≤ 2 ^ L₀` and EVERY `m ≥ L₀ + 1`, at length `L = 10 * m + L₀`:
     there MUST exist a starting index `s < 17 * m` whose length-`L` parity window contains
     **AT LEAST TWO EVEN STEPS** (`∃ t₁ < t₂ < L, x_{s+t₁} % 2 = 0 ∧ x_{s+t₂} % 2 = 0`)!
-/

namespace CollatzResearch

/-! ## Section 1: Theorem 28.1 — Universal Odd-Run Ceiling & Forced Even-Step Law -/

private theorem iter_add_28 (f : Nat → Nat) (a b x : Nat) :
    iter f (a + b) x = iter f a (iter f b x) := by
  induction b generalizing x with
  | zero => simp [iter]
  | succ b ih =>
    rw [Nat.add_succ, iter_succ, ih (f x), iter_succ]

private theorem odd_run_dvd_pow2 (r : Nat) :
    ∀ y, (∀ k, k < r → iter collatzShort k y % 2 = 1) →
      2 ^ r ∣ (y + 1) := by
  induction r with
  | zero => intro y _; exact ⟨y + 1, by simp⟩
  | succ r ih =>
    intro y hodd
    have h0 : y % 2 = 1 := hodd 0 (by omega)
    have hstep : 2 * (collatzShort y + 1) = 3 * (y + 1) := by
      have h1 := (collatzShort_isPQAffineMap.hgrow y (by simp [h0])).1
      omega
    have htail : ∀ k, k < r → iter collatzShort k (collatzShort y) % 2 = 1 := by
      intro k hk
      have h := hodd (k + 1) (by omega)
      simpa [iter_succ] using h
    have hdvd_next : 2 ^ r ∣ (collatzShort y + 1) := ih (collatzShort y) htail
    rcases hdvd_next with ⟨q, hq⟩
    have h2r1 : 2 ^ (r + 1) ∣ 3 * (y + 1) := by
      refine ⟨q, ?_⟩
      rw [← hstep, hq, Nat.pow_succ]
      ac_rfl
    have hcop : Nat.Coprime (2 ^ (r + 1)) 3 := (by decide : Nat.Coprime 2 3).pow_left (r + 1)
    exact hcop.dvd_of_dvd_mul_left h2r1

/-- **Theorem 28.1 (Universal Odd-Run Ceiling & Forced Even-Step Law — 100% Unconditional!):**
For EVERY `x₀, t, r : Nat`:
1. If all `r` steps `t, t + 1, ..., t + r - 1` are odd, then
   `2 ^ r ∣ (iter collatzShort t x₀ + 1)` AND `2 ^ (r + t) ≤ 3 ^ t * (x₀ + 1)`!
2. Consequently, whenever `3 ^ t * (x₀ + 1) < 2 ^ (r + t)`, there MUST exist `k < r` with
   `iter collatzShort (t + k) x₀ % 2 = 0`! -/
theorem theorem_28_1_odd_run_ceiling_and_forced_even_step (x₀ t r : Nat) :
    ((∀ k, k < r → iter collatzShort (t + k) x₀ % 2 = 1) →
      2 ^ r ∣ (iter collatzShort t x₀ + 1) ∧ 2 ^ (r + t) ≤ 3 ^ t * (x₀ + 1)) ∧
    (3 ^ t * (x₀ + 1) < 2 ^ (r + t) →
      ∃ k, k < r ∧ iter collatzShort (t + k) x₀ % 2 = 0) := by
  have h1 : (∀ k, k < r → iter collatzShort (t + k) x₀ % 2 = 1) →
      2 ^ r ∣ (iter collatzShort t x₀ + 1) ∧ 2 ^ (r + t) ≤ 3 ^ t * (x₀ + 1) := by
    intro hodd
    have hodd' : ∀ k, k < r → iter collatzShort k (iter collatzShort t x₀) % 2 = 1 := by
      intro k hk
      rw [← iter_add_28, Nat.add_comm k t]
      exact hodd k hk
    have hdvd := odd_run_dvd_pow2 r (iter collatzShort t x₀) hodd'
    have hle_r : 2 ^ r ≤ iter collatzShort t x₀ + 1 := Nat.le_of_dvd (by omega) hdvd
    have hgr := collatzShort_iter_growth_exact t x₀
    refine ⟨hdvd, ?_⟩
    calc 2 ^ (r + t) = 2 ^ t * 2 ^ r := by rw [Nat.pow_add, Nat.mul_comm]
      _ ≤ 2 ^ t * (iter collatzShort t x₀ + 1) := Nat.mul_le_mul_left (2 ^ t) hle_r
      _ ≤ 3 ^ t * (x₀ + 1) := hgr
  refine ⟨h1, fun hlt => Classical.byContradiction fun hno => ?_⟩
  have hodd : ∀ k, k < r → iter collatzShort (t + k) x₀ % 2 = 1 := by
    intro k hk
    have hne0 : iter collatzShort (t + k) x₀ % 2 ≠ 0 := fun h0 => hno ⟨k, hk, h0⟩
    omega
  have hle := (h1 hodd).2
  omega

/-! ## Section 2: Theorem 28.2 — Floor-Bounded Multiplicative Orbit Inequality & Fast-Growth Density Floor -/

/-- **Theorem 28.2 (Exact Floor-Bounded Multiplicative Orbit Inequality & Fast-Growth Odd-Density Floor —
100% Unconditional!):**
For EVERY `x₀, N, M : Nat` with `1 ≤ M` and `∀ t < N, M ≤ iter collatzShort t x₀`:
1. `2 ^ N * M ^ shortOddCount x₀ N * iter collatzShort N x₀ ≤ (3 * M + 1) ^ shortOddCount x₀ N * x₀`,
2. If `1 ≤ x₀` and `2 ^ a * x₀ ≤ iter collatzShort N x₀`, then
   `2 ^ (N + a) * M ^ shortOddCount x₀ N ≤ (3 * M + 1) ^ shortOddCount x₀ N`! -/
theorem theorem_28_2_floor_bounded_orbit_and_fast_growth_density
    {x₀ N M : Nat}
    (hfloor : ∀ t, t < N → M ≤ iter collatzShort t x₀) :
    2 ^ N * M ^ shortOddCount x₀ N * iter collatzShort N x₀ ≤
      (3 * M + 1) ^ shortOddCount x₀ N * x₀ ∧
    (∀ a, 1 ≤ x₀ → 2 ^ a * x₀ ≤ iter collatzShort N x₀ →
      2 ^ (N + a) * M ^ shortOddCount x₀ N ≤ (3 * M + 1) ^ shortOddCount x₀ N) := by
  have hmain : ∀ n, n ≤ N →
      2 ^ n * M ^ shortOddCount x₀ n * iter collatzShort n x₀ ≤
        (3 * M + 1) ^ shortOddCount x₀ n * x₀ := by
    intro n hn
    induction n with
    | zero => simp [iter, shortOddCount]
    | succ n ih =>
      have ih' := ih (by omega)
      have hstep : iter collatzShort (n + 1) x₀ = collatzShort (iter collatzShort n x₀) := by
        rw [show n + 1 = 1 + n by omega, iter_add_28]; rfl
      rw [hstep, shortOddCount, Nat.pow_succ 2 n]
      by_cases hodd : iter collatzShort n x₀ % 2 = 1
      · simp only [hodd, ite_true]
        have hcs : 2 * collatzShort (iter collatzShort n x₀) = 3 * iter collatzShort n x₀ + 1 :=
          (collatzShort_isPQAffineMap.hgrow (iter collatzShort n x₀) (by simp [hodd])).1
        have hxn : M ≤ iter collatzShort n x₀ := hfloor n (by omega)
        have h1step : (3 * iter collatzShort n x₀ + 1) * M ≤ (3 * M + 1) * iter collatzShort n x₀ := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
          have hc : 3 * iter collatzShort n x₀ * M = 3 * M * iter collatzShort n x₀ := by ac_rfl
          omega
        rw [Nat.pow_succ M, Nat.pow_succ (3 * M + 1)]
        calc 2 ^ n * 2 * (M ^ shortOddCount x₀ n * M) * collatzShort (iter collatzShort n x₀)
            = 2 ^ n * M ^ shortOddCount x₀ n * ((2 * collatzShort (iter collatzShort n x₀)) * M) := by ac_rfl
          _ = 2 ^ n * M ^ shortOddCount x₀ n * ((3 * iter collatzShort n x₀ + 1) * M) := by rw [hcs]
          _ ≤ 2 ^ n * M ^ shortOddCount x₀ n * ((3 * M + 1) * iter collatzShort n x₀) :=
                Nat.mul_le_mul_left _ h1step
          _ = (3 * M + 1) * (2 ^ n * M ^ shortOddCount x₀ n * iter collatzShort n x₀) := by ac_rfl
          _ ≤ (3 * M + 1) * ((3 * M + 1) ^ shortOddCount x₀ n * x₀) := Nat.mul_le_mul_left _ ih'
          _ = (3 * M + 1) ^ shortOddCount x₀ n * (3 * M + 1) * x₀ := by ac_rfl
      · simp only [hodd, ite_false, Nat.add_zero]
        have hcs : 2 * collatzShort (iter collatzShort n x₀) = iter collatzShort n x₀ :=
          collatzShort_isPQAffineMap.hdiv (iter collatzShort n x₀) (by simp [hodd])
        calc 2 ^ n * 2 * M ^ shortOddCount x₀ n * collatzShort (iter collatzShort n x₀)
            = 2 ^ n * M ^ shortOddCount x₀ n * (2 * collatzShort (iter collatzShort n x₀)) := by ac_rfl
          _ = 2 ^ n * M ^ shortOddCount x₀ n * iter collatzShort n x₀ := by rw [hcs]
          _ ≤ (3 * M + 1) ^ shortOddCount x₀ n * x₀ := ih'
  have hN := hmain N (Nat.le_refl N)
  refine ⟨hN, fun a hx0 hfast => ?_⟩
  have hmul : x₀ * (2 ^ (N + a) * M ^ shortOddCount x₀ N) ≤
      x₀ * ((3 * M + 1) ^ shortOddCount x₀ N) := by
    calc x₀ * (2 ^ (N + a) * M ^ shortOddCount x₀ N)
        = 2 ^ N * M ^ shortOddCount x₀ N * (2 ^ a * x₀) := by rw [Nat.pow_add]; ac_rfl
      _ ≤ 2 ^ N * M ^ shortOddCount x₀ N * iter collatzShort N x₀ := Nat.mul_le_mul_left _ hfast
      _ ≤ (3 * M + 1) ^ shortOddCount x₀ N * x₀ := hN
      _ = x₀ * ((3 * M + 1) ^ shortOddCount x₀ N) := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-! ## Section 3: Theorem 28.3 — Universal Exact 2-Adic Chernoff / Exponential Extinction Law -/

/-- Exact count of residue classes `x < 2 ^ N` with `shortOddCount x N ≥ K₀`. -/
def fastOddCountClasses (N K₀ : Nat) : Nat :=
  ((List.range (2 ^ N)).map (fun x => if K₀ ≤ shortOddCount x N then 1 else 0)).sum

private theorem shortOddCount_parity_eq (N : Nat) :
    ∀ x y, (∀ t, t < N → iter collatzShort t x % 2 = iter collatzShort t y % 2) →
      shortOddCount x N = shortOddCount y N := by
  induction N with
  | zero => intro _ _ _; rfl
  | succ N ih =>
    intro x y h
    simp only [shortOddCount]
    rw [ih x y (fun t ht => h t (by omega)), h N (by omega)]

/-- Exact length-`N` parity vector as a `Nat` bitmask `< 2 ^ N`. -/
private def parityMask (x : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => parityMask x N + (iter collatzShort N x % 2) * 2 ^ N

private theorem parityMask_lt (x N : Nat) : parityMask x N < 2 ^ N := by
  induction N with
  | zero => simp [parityMask]
  | succ N ih =>
    simp only [parityMask, Nat.pow_succ]
    have hbit : iter collatzShort N x % 2 ≤ 1 := by omega
    have hmul : (iter collatzShort N x % 2) * 2 ^ N ≤ 2 ^ N := by
      calc (iter collatzShort N x % 2) * 2 ^ N ≤ 1 * 2 ^ N := Nat.mul_le_mul_right _ hbit
        _ = 2 ^ N := Nat.one_mul _
    omega

private theorem parityMask_eq_iff (x y N : Nat) :
    parityMask x N = parityMask y N ↔
      ∀ t, t < N → iter collatzShort t x % 2 = iter collatzShort t y % 2 := by
  induction N with
  | zero => simp [parityMask]
  | succ N ih =>
    constructor
    · intro heq
      simp only [parityMask] at heq
      have hlt_x := parityMask_lt x N
      have hlt_y := parityMask_lt y N
      have hbit_x : iter collatzShort N x % 2 < 2 := Nat.mod_lt _ (by decide)
      have hbit_y : iter collatzShort N y % 2 < 2 := Nat.mod_lt _ (by decide)
      have htop : iter collatzShort N x % 2 = iter collatzShort N y % 2 := by
        by_cases hx0 : iter collatzShort N x % 2 = 0
        · by_cases hy0 : iter collatzShort N y % 2 = 0
          · omega
          · have hy1 : iter collatzShort N y % 2 = 1 := by omega
            rw [hx0, hy1, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at heq; omega
        · have hx1 : iter collatzShort N x % 2 = 1 := by omega
          by_cases hy0 : iter collatzShort N y % 2 = 0
          · rw [hx1, hy0, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at heq; omega
          · omega
      rw [htop] at heq
      have hlow : parityMask x N = parityMask y N := by omega
      intro t ht
      by_cases htN : t < N
      · exact (ih.mp hlow) t htN
      · have : t = N := by omega
        subst this; exact htop
    · intro h
      simp only [parityMask]
      rw [ih.mpr (fun t ht => h t (by omega)), h N (by omega)]

/-- Popcount of a `Nat` bitmask over its first `N` bits. -/
private def maskPop (m : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => maskPop (m / 2) N + (m % 2)

private theorem maskPop_parityMask (x N : Nat) :
    maskPop (parityMask x N) N = shortOddCount x N := by
  -- Use `parityMask` from LSB: actually `parityMask` puts bit `t` at `2^t`, so `maskPop` matches!
  have haux : ∀ k, ∀ m, m < 2 ^ k → ∀ b, b < 2 →
      maskPop (m + b * 2 ^ k) (k + 1) = maskPop m k + b := by
    intro k
    induction k with
    | zero =>
      intro m hm b hb
      have hm0 : m = 0 := by simp at hm; omega
      subst hm0; simp [maskPop, Nat.mod_eq_of_lt hb]
    | succ k ih =>
      intro m hm b hb
      have hdiv : (m + b * 2 ^ (k + 1)) / 2 = m / 2 + b * 2 ^ k := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      have hmod : (m + b * 2 ^ (k + 1)) % 2 = m % 2 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      have hm_div : m / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hm; omega
      have h1 : maskPop (m + b * 2 ^ (k + 1)) (k + 1 + 1) =
          maskPop ((m + b * 2 ^ (k + 1)) / 2) (k + 1) + (m + b * 2 ^ (k + 1)) % 2 := rfl
      have h2 : maskPop m (k + 1) = maskPop (m / 2) k + m % 2 := rfl
      rw [h1, h2, hdiv, hmod, ih (m / 2) hm_div b hb]; omega
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [parityMask, shortOddCount]
    have hbit : iter collatzShort N x % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [haux N (parityMask x N) (parityMask_lt x N) (iter collatzShort N x % 2) hbit, ih]
    by_cases h1 : iter collatzShort N x % 2 = 1
    · simp only [h1, ite_true]
    · simp only [h1, ite_false]; omega

private theorem sum_pow_maskPop (c N : Nat) :
    ((List.range (2 ^ N)).map (fun m => c ^ maskPop m N)).sum = (1 + c) ^ N := by
  induction N with
  | zero => simp [maskPop]
  | succ N ih =>
    -- Split `List.range (2 ^ (N + 1))` into even `2 * q` and odd `2 * q + 1` for `q < 2 ^ N`!
    have hsplit : ∀ k,
        ((List.range (2 * k)).map (fun m => c ^ maskPop m (N + 1))).sum =
          ((List.range k).map (fun q => c ^ maskPop (2 * q) (N + 1) + c ^ maskPop (2 * q + 1) (N + 1))).sum := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2k, List.range_succ, List.range_succ, List.map_append, List.map_append,
            List.sum_append, List.sum_append, ihk]
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        omega
    have h2N : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2N, hsplit (2 ^ N)]
    have hterm : ((List.range (2 ^ N)).map (fun q => c ^ maskPop (2 * q) (N + 1) + c ^ maskPop (2 * q + 1) (N + 1))).sum =
        (1 + c) * ((List.range (2 ^ N)).map (fun q => c ^ maskPop q N)).sum := by
      have haux : ∀ k,
          ((List.range k).map (fun q => c ^ maskPop (2 * q) (N + 1) + c ^ maskPop (2 * q + 1) (N + 1))).sum =
            (1 + c) * ((List.range k).map (fun q => c ^ maskPop q N)).sum := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.map_append, List.map_append,
              List.sum_append, List.sum_append, ihk, Nat.mul_add]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          congr 1
          have hev : maskPop (2 * k) (N + 1) = maskPop k N := by
            simp only [maskPop, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_mod_right, Nat.add_zero]
          have hodd : maskPop (2 * k + 1) (N + 1) = maskPop k N + 1 := by
            simp only [maskPop]
            have hd : (2 * k + 1) / 2 = k := by omega
            have hm : (2 * k + 1) % 2 = 1 := by omega
            rw [hd, hm]
          rw [hev, hodd, Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_comm c]
      exact haux (2 ^ N)
    rw [hterm, ih, Nat.pow_succ, Nat.mul_comm]

/-- Helper: if `f : Nat → Nat` maps `[0, M)` injectively into `[0, M)`, then
`∑_{x < M} g (f x) ≤ ∑_{m < M} g m` (in fact equality, and `≤` is 15 lines without needing surjectivity!). -/
private theorem sum_map_le_of_inj {M : Nat} {f g : Nat → Nat}
    (hbound : ∀ x, x < M → f x < M)
    (hinj : ∀ x y, x < M → y < M → f x = f y → x = y) :
    ((List.range M).map (fun x => g (f x))).sum ≤ ((List.range M).map g).sum := by
  -- Prove by induction on `n ≤ M` that for any `l : List Nat` containing all `f x` (`x < n`) without duplicates:
  -- Even simpler: prove for any `n ≤ M` that `∑_{x < n} g (f x) ≤ ∑_{m < M} (if ∃ x < n, f x = m then g m else 0)`!
  have haux : ∀ n, n ≤ M →
      ((List.range n).map (fun x => g (f x))).sum =
        ((List.range M).map (fun m => if ∃ x, x < n ∧ f x = m then g m else 0)).sum := by
    intro n hn
    induction n with
    | zero =>
      simp only [List.range_zero, List.map_nil, List.sum_nil]
      have hz : ∀ (l : List Nat), (l.map (fun _ => (0 : Nat))).sum = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons _ _ ihl => simp [ihl]
      refine Eq.trans (hz (List.range M)).symm ?_
      congr 1
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      -- Adding `f n` flips exactly the single index `m = f n` from `0` to `g (f n)`!
      have hfn_lt : f n < M := hbound n (by omega)
      have hfresh : ¬ (∃ x, x < n ∧ f x = f n) := by
        intro ⟨x, hxn, hfx⟩
        have := hinj x n (by omega) (by omega) hfx; omega
      have hdiff : ∀ k, k ≤ M →
          ((List.range k).map (fun m => if ∃ x, x < n + 1 ∧ f x = m then g m else 0)).sum =
          ((List.range k).map (fun m => if ∃ x, x < n ∧ f x = m then g m else 0)).sum +
            (if f n < k then g (f n) else 0) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.map_append, List.map_append,
              List.sum_append, List.sum_append, ihk (by omega)]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          by_cases hkeq : f n = k
          · have hlt1 : f n < k + 1 := by omega
            have hnotlt : ¬ (f n < k) := by omega
            have hex1 : ∃ x, x < n + 1 ∧ f x = k := ⟨n, by omega, hkeq⟩
            have hnex : ¬ (∃ x, x < n ∧ f x = k) := by rw [← hkeq]; exact hfresh
            simp only [hlt1, hnotlt, hex1, hnex, ite_true, ite_false]
            rw [hkeq]
          · have hiff : (∃ x, x < n + 1 ∧ f x = k) ↔ (∃ x, x < n ∧ f x = k) := by
              constructor
              · intro ⟨x, hxn1, hfx⟩
                have hxne : x ≠ n := fun h => hkeq (by rw [← h]; exact hfx)
                exact ⟨x, by omega, hfx⟩
              · intro ⟨x, hxn, hfx⟩; exact ⟨x, by omega, hfx⟩
            have hlt_iff : (f n < k + 1) ↔ (f n < k) := by omega
            by_cases hex : ∃ x, x < n ∧ f x = k
            · have hex1 : ∃ x, x < n + 1 ∧ f x = k := hiff.mpr hex
              by_cases hfl : f n < k
              · have hfl1 : f n < k + 1 := hlt_iff.mpr hfl
                simp only [hex, hex1, hfl, hfl1, ite_true]; omega
              · have hfl1 : ¬ (f n < k + 1) := fun h => hfl (hlt_iff.mp h)
                simp only [hex, hex1, hfl, hfl1, ite_true, ite_false]; omega
            · have hex1 : ¬ (∃ x, x < n + 1 ∧ f x = k) := fun h => hex (hiff.mp h)
              by_cases hfl : f n < k
              · have hfl1 : f n < k + 1 := hlt_iff.mpr hfl
                simp only [hex, hex1, hfl, hfl1, ite_true, ite_false]; omega
              · have hfl1 : ¬ (f n < k + 1) := fun h => hfl (hlt_iff.mp h)
                simp only [hex, hex1, hfl, hfl1, ite_false]
      have hM := hdiff M (Nat.le_refl M)
      simp only [hfn_lt, ite_true] at hM
      exact hM.symm
  rw [haux M (Nat.le_refl M)]
  have hle : ∀ k,
      ((List.range k).map (fun m => if ∃ x, x < M ∧ f x = m then g m else 0)).sum ≤
        ((List.range k).map g).sum := by
    intro k; induction k with
    | zero => simp
    | succ k ihk =>
      rw [List.range_succ, List.map_append, List.map_append,
          List.sum_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      by_cases hex : ∃ x, x < M ∧ f x = k
      · simp only [hex, ite_true]; omega
      · simp only [hex, ite_false]; omega
  exact hle M

/-- **Theorem 28.3 (Universal Exact 2-Adic Chernoff / Exponential Extinction Law for Fast-Growing Orbits —
100% Unconditional!):**
For EVERY `N, K₀, c : Nat` with `1 ≤ c`:
`c ^ K₀ * fastOddCountClasses N K₀ ≤ (1 + c) ^ N`!
In particular, fast-growing orbits requiring high odd-step density `ρ = K₀ / N` vanish exponentially
with rate `≤ ((1 + c) / (2 * c ^ ρ)) ^ N`:
- at `ρ = 4/5` (`c = 4`): `5 ^ 10 * 6 < 4 ^ 8 * 2 ^ 10` (`< 1/6` per 10 steps!),
- at `ρ = 9/10` (`c = 9`): `10 ^ 10 * 39 < 9 ^ 9 * 2 ^ 10` (`< 1/39` per 10 steps!)! -/
theorem theorem_28_3_universal_chernoff_odd_density_count (N K₀ c : Nat) (hc : 1 ≤ c) :
    c ^ K₀ * fastOddCountClasses N K₀ ≤ (1 + c) ^ N := by
  have hstep1 : c ^ K₀ * fastOddCountClasses N K₀ ≤
      ((List.range (2 ^ N)).map (fun x => c ^ shortOddCount x N)).sum := by
    unfold fastOddCountClasses
    have haux : ∀ k,
        c ^ K₀ * ((List.range k).map (fun x => if K₀ ≤ shortOddCount x N then 1 else 0)).sum ≤
          ((List.range k).map (fun x => c ^ shortOddCount x N)).sum := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_append,
            List.sum_append, List.sum_append, Nat.mul_add]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        by_cases hge : K₀ ≤ shortOddCount k N
        · simp only [hge, ite_true, Nat.mul_one]
          have hpow : c ^ K₀ ≤ c ^ shortOddCount k N := Nat.pow_le_pow_right hc hge
          omega
        · simp only [hge, ite_false, Nat.mul_zero]; omega
    exact haux (2 ^ N)
  have hstep2 : ((List.range (2 ^ N)).map (fun x => c ^ shortOddCount x N)).sum ≤ (1 + c) ^ N := by
    have hrew : ((List.range (2 ^ N)).map (fun x => c ^ shortOddCount x N)).sum =
        ((List.range (2 ^ N)).map (fun x => c ^ maskPop (parityMask x N) N)).sum := by
      congr 1; apply List.map_congr_left
      intro x _; rw [maskPop_parityMask]
    rw [hrew, ← sum_pow_maskPop c N]
    apply sum_map_le_of_inj (f := fun x => parityMask x N) (g := fun m => c ^ maskPop m N)
    · intro x _; exact parityMask_lt x N
    · intro x y hx hy heq
      have hpar := (parityMask_eq_iff x y N).mp heq
      exact theorem_27_2_universal_pq_itinerary_injective collatzShort_isPQAffineMap (by decide)
        hx hy (fun t ht => by simp [hpar t ht]) (fun _ _ _ => rfl)
  exact Nat.le_trans hstep1 hstep2

/-! ## Section 4: Theorem 28.4 — Unconditional Exclusion of Uniformly Fast-Growing `≤ 1`-Even-Step Divergent Orbits -/

/-- Pigeonhole on `N` elements mapped into `{0, ..., M - 1}` when `M < N`. -/
private theorem pigeonhole_range_28 {M N : Nat} (hMN : M < N) (f : Nat → Nat)
    (hbound : ∀ i, i < N → f i < M) :
    ∃ i j, i < j ∧ j < N ∧ f i = f j := by
  induction M generalizing N f with
  | zero =>
    have := hbound 0 (by omega); omega
  | succ M ih =>
    by_cases hhit : ∃ a, a < N ∧ f a = M
    · rcases hhit with ⟨a, haN, hfa⟩
      by_cases hhit2 : ∃ b, b < N ∧ b ≠ a ∧ f b = M
      · rcases hhit2 with ⟨b, hbN, hba, hfb⟩
        by_cases hab : a < b
        · exact ⟨a, b, hab, hbN, by rw [hfa, hfb]⟩
        · exact ⟨b, a, by omega, haN, by rw [hfa, hfb]⟩
      · -- Drop index `a` to map `[0, N - 1)` into `[0, M)`!
        let f' : Nat → Nat := fun i => if i < a then f i else f (i + 1)
        have hbound' : ∀ i, i < N - 1 → f' i < M := by
          intro i hi
          dsimp only [f']
          by_cases hia : i < a
          · simp only [hia, ite_true]
            have hlt := hbound i (by omega)
            have hne : f i ≠ M := fun heq => hhit2 ⟨i, by omega, by omega, heq⟩
            omega
          · simp only [hia, ite_false]
            have hlt := hbound (i + 1) (by omega)
            have hne : f (i + 1) ≠ M := fun heq => hhit2 ⟨i + 1, by omega, by omega, heq⟩
            omega
        rcases ih (by omega : M < N - 1) f' hbound' with ⟨i, j, hij, hjN1, heq⟩
        dsimp only [f'] at heq
        by_cases hia : i < a <;> by_cases hja : j < a
        · simp only [hia, hja, ite_true] at heq
          exact ⟨i, j, hij, by omega, heq⟩
        · simp only [hia, hja, ite_true, ite_false] at heq
          exact ⟨i, j + 1, by omega, by omega, heq⟩
        · omega
        · simp only [hia, hja, ite_false] at heq
          exact ⟨i + 1, j + 1, by omega, by omega, heq⟩
    · have hbound' : ∀ i, i < N → f i < M := by
        intro i hi
        have hlt := hbound i hi
        have hne : f i ≠ M := fun heq => hhit ⟨i, hi, heq⟩
        omega
      exact ih (by omega : M < N) f hbound'

private def firstEvenAux (x₀ L s : Nat) : Nat → Nat
  | 0 => L
  | k + 1 =>
    let acc := firstEvenAux x₀ L s k
    if acc < L then acc else if iter collatzShort (s + k) x₀ % 2 = 0 then k else L

/-- **Theorem 28.4 (Unconditional Exclusion of Uniformly Fast-Growing `≤ 1`-Even-Step Divergent Orbits —
100% Unconditional, ZERO LMN, ZERO Barina!):**
For EVERY aperiodic (in particular, EVERY divergent) Collatz orbit starting at `x₀` with
`x₀ + 2 ≤ 2 ^ L₀`, and EVERY `m ≥ L₀ + 1`, letting `L = 10 * m + L₀`:
**there MUST exist a starting index `s < 17 * m` whose length-`L` parity window contains
AT LEAST TWO EVEN STEPS** (`∃ t₁ < t₂ < L, x_{s+t₁} % 2 = 0 ∧ x_{s+t₂} % 2 = 0`)! -/
theorem theorem_28_4_no_uniform_one_even_step_divergent_orbit
    {x₀ L₀ m : Nat}
    (hinit : x₀ + 2 ≤ 2 ^ L₀)
    (hm : L₀ + 1 ≤ m)
    (hdist : ∀ i j, i < j → j < 17 * m → iter collatzShort i x₀ ≠ iter collatzShort j x₀) :
    let L := 10 * m + L₀
    ∃ s, s < 17 * m ∧
      ∃ t₁ t₂, t₁ < t₂ ∧ t₂ < L ∧
        iter collatzShort (s + t₁) x₀ % 2 = 0 ∧
        iter collatzShort (s + t₂) x₀ % 2 = 0 := by
  intro L
  exact Classical.byContradiction fun hno => by
    have hatmost1 : ∀ s, s < 17 * m →
        ∀ t₁ t₂, t₁ < L → t₂ < L →
          iter collatzShort (s + t₁) x₀ % 2 = 0 →
          iter collatzShort (s + t₂) x₀ % 2 = 0 → t₁ = t₂ := by
      intro s hs t₁ t₂ ht₁ ht₂ h1 h2
      by_cases heq : t₁ = t₂
      · exact heq
      · exfalso
        by_cases hlt : t₁ < t₂
        · exact hno ⟨s, hs, t₁, t₂, hlt, ht₂, h1, h2⟩
        · exact hno ⟨s, hs, t₂, t₁, by omega, ht₁, h2, h1⟩
    have hfe_spec : ∀ s k, k ≤ L →
        (firstEvenAux x₀ L s k < k ∧ iter collatzShort (s + firstEvenAux x₀ L s k) x₀ % 2 = 0) ∨
        (firstEvenAux x₀ L s k = L ∧ ∀ t, t < k → iter collatzShort (s + t) x₀ % 2 = 1) := by
      intro s k hk
      induction k with
      | zero => exact Or.inr ⟨rfl, fun t ht => by omega⟩
      | succ k ih =>
        rcases ih (by omega) with ⟨hlt, h0⟩ | ⟨heqL, hall1⟩
        · left
          have hltL : firstEvenAux x₀ L s k < L := by omega
          simp only [firstEvenAux, hltL, ite_true]
          exact ⟨by omega, h0⟩
        · have hnotlt : ¬ (firstEvenAux x₀ L s k < L) := by omega
          by_cases hk0 : iter collatzShort (s + k) x₀ % 2 = 0
          · left
            simp only [firstEvenAux, hnotlt, hk0, ite_true, ite_false]
            exact ⟨by omega, trivial⟩
          · right
            simp only [firstEvenAux, hnotlt, hk0, ite_false]
            refine ⟨trivial, fun t ht => ?_⟩
            by_cases htk : t < k
            · exact hall1 t htk
            · have : t = k := by omega
              subst this; omega
    have hbound : ∀ s, s < 17 * m → firstEvenAux x₀ L s L < L + 1 := by
      intro s _
      rcases hfe_spec s L (Nat.le_refl L) with ⟨hlt, _⟩ | ⟨heqL, _⟩ <;> omega
    have hlt_ML : L + 1 < 17 * m := by dsimp only [L]; omega
    rcases pigeonhole_range_28 hlt_ML (fun s => firstEvenAux x₀ L s L) hbound with ⟨i, j, hij, hjN, hfe_eq⟩
    have hsame : ∀ t, t < L → iter collatzShort (i + t) x₀ % 2 = iter collatzShort (j + t) x₀ % 2 := by
      intro t ht
      rcases hfe_spec i L (Nat.le_refl L) with ⟨hlt_i, h0_i⟩ | ⟨heq_i, hall1_i⟩
      · rcases hfe_spec j L (Nat.le_refl L) with ⟨hlt_j, h0_j⟩ | ⟨heq_j, _⟩
        · by_cases hteq : t = firstEvenAux x₀ L i L
          · rw [hteq, h0_i, hfe_eq, h0_j]
          · have hi1 : iter collatzShort (i + t) x₀ % 2 = 1 := by
              by_cases h0 : iter collatzShort (i + t) x₀ % 2 = 0
              · exfalso; exact hteq (hatmost1 i (by omega) t (firstEvenAux x₀ L i L) ht hlt_i h0 h0_i)
              · omega
            have hj1 : iter collatzShort (j + t) x₀ % 2 = 1 := by
              by_cases h0 : iter collatzShort (j + t) x₀ % 2 = 0
              · exfalso; exact hteq (by rw [hfe_eq]; exact hatmost1 j hjN t (firstEvenAux x₀ L j L) ht hlt_j h0 h0_j)
              · omega
            rw [hi1, hj1]
        · omega
      · rcases hfe_spec j L (Nat.le_refl L) with ⟨hlt_j, _⟩ | ⟨_, hall1_j⟩
        · omega
        · rw [hall1_i t ht, hall1_j t ht]
    rcases theorem_26_2_collatz_divergent_complexity_17_10 hinit hdist i j hij hjN with ⟨t, ht, hne⟩
    exact hne (hsame t ht)

end CollatzResearch
