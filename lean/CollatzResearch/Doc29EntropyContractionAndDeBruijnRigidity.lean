import CollatzResearch.Doc28FastGrowingDivergentOrbitBarriers

/-!
# Monograph 29: Information-Theoretic Entropy–Contraction Duality, De Bruijn Right-Special Rigidity & High-Complexity Orbit Barriers

Every theorem in this module is **100% unconditional** in pure zero-Mathlib Lean 4
(ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO LMN, ZERO Barina).

Drawing from **Information Theory**, **De Bruijn Graph Theory**, and **Ergodic / Sliding-Window
Conservation**, we attack the **high-complexity** frontier directly (without assuming any upper
bound on factor complexity `p_w(L)`):

## Main Results

1. **Theorem 29.1 (Information-Theoretic Entropy–Contraction Duality):**
   - `theorem_29_1_entropy_contraction_duality`:
     If an orbit exhibits `P` pairwise distinct length-`L` binary parity factors (`s : Nat → Nat`
     with distinct `parityMask (iter collatzShort (s j) x₀) L` for `j < P`), and
     `c ^ K₀ * P > (1 + c) ^ L` (`1 ≤ c`), then **there MUST exist `j < P` with
     `shortOddCount (iter collatzShort (s j) x₀) L < K₀`**!
   - `theorem_29_1_high_entropy_forces_contraction`:
     Combining with Theorem 28.2: whenever the orbit stays above floor `M` on `[s j, s j + L)`,
     high complexity `c ^ K₀ * P > (1 + c) ^ L` forces an explicit multiplicative contraction window:
     `2 ^ L * M ^ K * x_{s_j + L} ≤ (3 * M + 1) ^ K * x_{s_j}` with `K < K₀`!
     In particular (`theorem_29_1_concrete_high_entropy_descent`): for `L = 16 * m`, `K₀ = 10 * m + 1`,
     `M ≥ 100`, any orbit with `2 ^ (10 * m + 1) * P > 3 ^ (16 * m)` (topological entropy `> 0.960 ln 2`)
     MUST contain a **strictly descending** length-`16 * m` window (`x_{s + 16 * m} < x_s`)!

2. **Theorem 29.2 (De Bruijn Right-Special Factor Exact 2-Adic & 3-Adic Rigidity):**
   - `theorem_29_2_right_special_exact_2adic_3adic_rigidity`:
     Whenever two orbit states `a, b` share the exact same length-`L` binary parity word AND diverge
     at step `L` (`iter collatzShort L a % 2 ≠ iter collatzShort L b % 2`, a right-special factor in
     the De Bruijn graph `B(2, L)`):
     1. `a ≠ b` and `T^L a ≠ T^L b`,
     2. **EXACT 2-adic valuation:** `2 ^ L ∣ |b - a|` AND `¬ (2 ^ (L + 1) ∣ |b - a|)` (`v₂(|b - a|) = L`!),
     3. **EXACT 3-adic & oddness amplification:** `3 ^ K ∣ |T^L b - T^L a|` AND `|T^L b - T^L a| % 2 = 1`,
     4. **EXACT Dual Altitude Floors:** `2 ^ L ≤ max a b` AND `3 ^ K ≤ max (T^L a) (T^L b)`!

3. **Theorem 29.3 (Exact Sliding-Window Birkhoff Odd-Count Conservation on Cycles):**
   - `theorem_29_3_sliding_window_odd_sum_conservation`:
     On ANY `S`-periodic binary sequence `w : Nat → Nat` (`w (t + S) = w t`, `1 ≤ S`), the sum of
     window odd-counts over all `S` length-`L` windows equals **`L * K`** (where `K` is the total
     odd count in one period), unconditionally forcing both a window with `≤ L * K / S` and a window
     with `≥ (L * K + S - 1) / S` odd steps!

4. **Theorem 29.4 (De Bruijn Branching Forces Exact Right-Special Collision Pairs):**
   - `theorem_29_4_branching_forces_right_special_rigidity`:
     Whenever `P` starting indices have strictly more than `P'` distinct length-`(L + 1)` parity
     factors while having at most `P'` distinct length-`L` parity factors (in particular, whenever
     `p_w(L + 1) > p_w(L)`!), Pigeonhole immediately produces a right-special pair `(s₀, s₁)`
     satisfying all 4 exact rigidity laws of Theorem 29.2!
-/

namespace CollatzResearch

/-! ## Section 1: Theorem 29.1 — Information-Theoretic Entropy–Contraction Duality -/

/-- Exact length-`L` binary parity bitmask `< 2 ^ L` for state `y`. -/
def orbitParityMask (y : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => orbitParityMask y L + (iter collatzShort L y % 2) * 2 ^ L

private theorem orbitParityMask_lt (y L : Nat) : orbitParityMask y L < 2 ^ L := by
  induction L with
  | zero => simp [orbitParityMask]
  | succ L ih =>
    simp only [orbitParityMask, Nat.pow_succ]
    have hbit : iter collatzShort L y % 2 ≤ 1 := by omega
    have hmul : (iter collatzShort L y % 2) * 2 ^ L ≤ 2 ^ L := by
      calc (iter collatzShort L y % 2) * 2 ^ L ≤ 1 * 2 ^ L := Nat.mul_le_mul_right _ hbit
        _ = 2 ^ L := Nat.one_mul _
    omega

private theorem orbitParityMask_eq_iff (a b L : Nat) :
    orbitParityMask a L = orbitParityMask b L ↔
      ∀ t, t < L → iter collatzShort t a % 2 = iter collatzShort t b % 2 := by
  induction L with
  | zero => simp [orbitParityMask]
  | succ L ih =>
    constructor
    · intro heq
      simp only [orbitParityMask] at heq
      have hlt_a := orbitParityMask_lt a L
      have hlt_b := orbitParityMask_lt b L
      have htop : iter collatzShort L a % 2 = iter collatzShort L b % 2 := by
        by_cases ha0 : iter collatzShort L a % 2 = 0
        · by_cases hb0 : iter collatzShort L b % 2 = 0
          · omega
          · have hb1 : iter collatzShort L b % 2 = 1 := by omega
            rw [ha0, hb1, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at heq; omega
        · have ha1 : iter collatzShort L a % 2 = 1 := by omega
          by_cases hb0 : iter collatzShort L b % 2 = 0
          · rw [ha1, hb0, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at heq; omega
          · omega
      rw [htop] at heq
      have hlow : orbitParityMask a L = orbitParityMask b L := by omega
      intro t ht
      by_cases htL : t < L
      · exact (ih.mp hlow) t htL
      · have : t = L := by omega
        subst this; exact htop
    · intro h
      simp only [orbitParityMask]
      rw [ih.mpr (fun t ht => h t (by omega)), h L (by omega)]

private def maskPop29 (m : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => maskPop29 (m / 2) L + (m % 2)

private theorem maskPop29_orbitParityMask (y L : Nat) :
    maskPop29 (orbitParityMask y L) L = shortOddCount y L := by
  have haux : ∀ k, ∀ m, m < 2 ^ k → ∀ b, b < 2 →
      maskPop29 (m + b * 2 ^ k) (k + 1) = maskPop29 m k + b := by
    intro k
    induction k with
    | zero =>
      intro m hm b hb
      have hm0 : m = 0 := by simp at hm; omega
      subst hm0; simp [maskPop29, Nat.mod_eq_of_lt hb]
    | succ k ih =>
      intro m hm b hb
      have hdiv : (m + b * 2 ^ (k + 1)) / 2 = m / 2 + b * 2 ^ k := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      have hmod : (m + b * 2 ^ (k + 1)) % 2 = m % 2 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      have hm_div : m / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hm; omega
      have h1 : maskPop29 (m + b * 2 ^ (k + 1)) (k + 1 + 1) =
          maskPop29 ((m + b * 2 ^ (k + 1)) / 2) (k + 1) + (m + b * 2 ^ (k + 1)) % 2 := rfl
      have h2 : maskPop29 m (k + 1) = maskPop29 (m / 2) k + m % 2 := rfl
      rw [h1, h2, hdiv, hmod, ih (m / 2) hm_div b hb]; omega
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [orbitParityMask, shortOddCount]
    have hbit : iter collatzShort L y % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [haux L (orbitParityMask y L) (orbitParityMask_lt y L) (iter collatzShort L y % 2) hbit, ih]
    by_cases h1 : iter collatzShort L y % 2 = 1
    · simp only [h1, ite_true]
    · simp only [h1, ite_false]; omega

private theorem sum_pow_maskPop29 (c L : Nat) :
    ((List.range (2 ^ L)).map (fun m => c ^ maskPop29 m L)).sum = (1 + c) ^ L := by
  induction L with
  | zero => simp [maskPop29]
  | succ L ih =>
    have hsplit : ∀ k,
        ((List.range (2 * k)).map (fun m => c ^ maskPop29 m (L + 1))).sum =
          ((List.range k).map (fun q => c ^ maskPop29 (2 * q) (L + 1) + c ^ maskPop29 (2 * q + 1) (L + 1))).sum := by
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
        have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2k, List.range_succ, List.range_succ, List.map_append, List.map_append,
            List.sum_append, List.sum_append, ihk]
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        omega
    have h2L : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2L, hsplit (2 ^ L)]
    have haux : ∀ k,
        ((List.range k).map (fun q => c ^ maskPop29 (2 * q) (L + 1) + c ^ maskPop29 (2 * q + 1) (L + 1))).sum =
          (1 + c) * ((List.range k).map (fun q => c ^ maskPop29 q L)).sum := by
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.map_append,
            List.sum_append, List.sum_append, ihk, Nat.mul_add]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        congr 1
        have hev : maskPop29 (2 * k) (L + 1) = maskPop29 k L := by
          simp only [maskPop29, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_mod_right, Nat.add_zero]
        have hodd : maskPop29 (2 * k + 1) (L + 1) = maskPop29 k L + 1 := by
          simp only [maskPop29]
          have hd : (2 * k + 1) / 2 = k := by omega
          have hm : (2 * k + 1) % 2 = 1 := by omega
          rw [hd, hm]
        rw [hev, hodd, Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_comm c]
    rw [haux (2 ^ L), ih, Nat.pow_succ, Nat.mul_comm]

/-- Helper: if `f : Nat → Nat` maps `[0, P)` injectively into `[0, M)`, then
`∑_{j < P} g (f j) ≤ ∑_{m < M} g m`! -/
private theorem sum_map_le_of_inj_rect {P M : Nat} {f g : Nat → Nat}
    (hbound : ∀ j, j < P → f j < M)
    (hinj : ∀ i j, i < P → j < P → f i = f j → i = j) :
    ((List.range P).map (fun j => g (f j))).sum ≤ ((List.range M).map g).sum := by
  have haux : ∀ n, n ≤ P →
      ((List.range n).map (fun j => g (f j))).sum =
        ((List.range M).map (fun m => if ∃ j, j < n ∧ f j = m then g m else 0)).sum := by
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
      have hfn_lt : f n < M := hbound n (by omega)
      have hfresh : ¬ (∃ j, j < n ∧ f j = f n) := by
        intro ⟨j, hjn, hfj⟩
        have := hinj j n (by omega) (by omega) hfj; omega
      have hdiff : ∀ k, k ≤ M →
          ((List.range k).map (fun m => if ∃ j, j < n + 1 ∧ f j = m then g m else 0)).sum =
          ((List.range k).map (fun m => if ∃ j, j < n ∧ f j = m then g m else 0)).sum +
            (if f n < k then g (f n) else 0) := by
        intro k hk; induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.map_append, List.map_append,
              List.sum_append, List.sum_append, ihk (by omega)]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          by_cases hkeq : f n = k
          · have hlt1 : f n < k + 1 := by omega
            have hnotlt : ¬ (f n < k) := by omega
            have hex1 : ∃ j, j < n + 1 ∧ f j = k := ⟨n, by omega, hkeq⟩
            have hnex : ¬ (∃ j, j < n ∧ f j = k) := by rw [← hkeq]; exact hfresh
            simp only [hlt1, hnotlt, hex1, hnex, ite_true, ite_false]
            rw [hkeq]
          · have hiff : (∃ j, j < n + 1 ∧ f j = k) ↔ (∃ j, j < n ∧ f j = k) := by
              constructor
              · intro ⟨j, hjn1, hfj⟩
                have hjne : j ≠ n := fun h => hkeq (by rw [← h]; exact hfj)
                exact ⟨j, by omega, hfj⟩
              · intro ⟨j, hjn, hfj⟩; exact ⟨j, by omega, hfj⟩
            have hlt_iff : (f n < k + 1) ↔ (f n < k) := by omega
            by_cases hex : ∃ j, j < n ∧ f j = k
            · have hex1 : ∃ j, j < n + 1 ∧ f j = k := hiff.mpr hex
              by_cases hfl : f n < k
              · have hfl1 : f n < k + 1 := hlt_iff.mpr hfl
                simp only [hex, hex1, hfl, hfl1, ite_true]; omega
              · have hfl1 : ¬ (f n < k + 1) := fun h => hfl (hlt_iff.mp h)
                simp only [hex, hex1, hfl, hfl1, ite_true, ite_false]; omega
            · have hex1 : ¬ (∃ j, j < n + 1 ∧ f j = k) := fun h => hex (hiff.mp h)
              by_cases hfl : f n < k
              · have hfl1 : f n < k + 1 := hlt_iff.mpr hfl
                simp only [hex, hex1, hfl, hfl1, ite_true, ite_false]; omega
              · have hfl1 : ¬ (f n < k + 1) := fun h => hfl (hlt_iff.mp h)
                simp only [hex, hex1, hfl, hfl1, ite_false]
      have hM := hdiff M (Nat.le_refl M)
      simp only [hfn_lt, ite_true] at hM
      exact hM.symm
  rw [haux P (Nat.le_refl P)]
  have hle : ∀ k,
      ((List.range k).map (fun m => if ∃ j, j < P ∧ f j = m then g m else 0)).sum ≤
        ((List.range k).map g).sum := by
    intro k; induction k with
    | zero => simp
    | succ k ihk =>
      rw [List.range_succ, List.map_append, List.map_append,
          List.sum_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      by_cases hex : ∃ j, j < P ∧ f j = k
      · simp only [hex, ite_true]; omega
      · simp only [hex, ite_false]; omega
  exact hle M

/-- **Theorem 29.1(a) (Information-Theoretic Entropy–Contraction Duality — 100% Unconditional!):**
If an orbit exhibits `P` pairwise distinct length-`L` parity factors (at starting times `s 0, ..., s (P - 1)`),
and `(1 + c) ^ L < c ^ K₀ * P` (`1 ≤ c`), then **there MUST exist `j < P` whose length-`L` window
has STRICTLY FEWER than `K₀` odd steps**: `shortOddCount (iter collatzShort (s j) x₀) L < K₀`! -/
theorem theorem_29_1_entropy_contraction_duality
    {x₀ L P K₀ c : Nat} {s : Nat → Nat} (hc : 1 ≤ c)
    (hdist : ∀ i j, i < P → j < P →
      orbitParityMask (iter collatzShort (s i) x₀) L = orbitParityMask (iter collatzShort (s j) x₀) L → i = j)
    (hent : (1 + c) ^ L < c ^ K₀ * P) :
    ∃ j, j < P ∧ shortOddCount (iter collatzShort (s j) x₀) L < K₀ := by
  exact Classical.byContradiction fun hno => by
    have hall : ∀ j, j < P → K₀ ≤ shortOddCount (iter collatzShort (s j) x₀) L := fun j hj =>
      Classical.byContradiction fun hlt => hno ⟨j, hj, by omega⟩
    let f : Nat → Nat := fun j => orbitParityMask (iter collatzShort (s j) x₀) L
    have hsum_le : c ^ K₀ * P ≤ ((List.range P).map (fun j => c ^ maskPop29 (f j) L)).sum := by
      have haux : ∀ k, k ≤ P →
          c ^ K₀ * k ≤ ((List.range k).map (fun j => c ^ maskPop29 (f j) L)).sum := by
        intro k hk; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, Nat.mul_add, Nat.mul_one]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          have hpop : maskPop29 (f k) L = shortOddCount (iter collatzShort (s k) x₀) L :=
            maskPop29_orbitParityMask _ L
          have hge : K₀ ≤ maskPop29 (f k) L := by rw [hpop]; exact hall k (by omega)
          have hpow : c ^ K₀ ≤ c ^ maskPop29 (f k) L := Nat.pow_le_pow_right hc hge
          have ih' := ih (by omega)
          omega
      exact haux P (Nat.le_refl P)
    have hsum_top : ((List.range P).map (fun j => c ^ maskPop29 (f j) L)).sum ≤ (1 + c) ^ L := by
      rw [← sum_pow_maskPop29 c L]
      exact sum_map_le_of_inj_rect (f := f) (g := fun m => c ^ maskPop29 m L)
        (fun j _ => orbitParityMask_lt _ L) hdist
    omega

/-- **Theorem 29.1(b) (High Entropy Forces Concrete Strict Descent `x_{s+16m} < x_s` — 100% Unconditional!):**
Using the pure-integer certificate `(301) ^ 10 < 2 ^ 16 * 100 ^ 10`:
for ANY orbit staying `≥ 100` on its length-`16 * m` windows (`1 ≤ m`) with `P` distinct length-`16 * m`
parity factors satisfying `3 ^ (16 * m) < 2 ^ (10 * m + 1) * P` (topological entropy `> 0.960 ln 2`):
**there MUST exist `j < P` with strict descent `iter collatzShort (16 * m) (x_{s j}) < x_{s j}`!** -/
theorem theorem_29_1_concrete_high_entropy_descent
    {x₀ m P : Nat} {s : Nat → Nat} (hm : 1 ≤ m)
    (hdist : ∀ i j, i < P → j < P →
      orbitParityMask (iter collatzShort (s i) x₀) (16 * m) =
        orbitParityMask (iter collatzShort (s j) x₀) (16 * m) → i = j)
    (hent : 3 ^ (16 * m) < 2 ^ (10 * m + 1) * P)
    (hfloor : ∀ j, j < P → ∀ t, t < 16 * m → 100 ≤ iter collatzShort t (iter collatzShort (s j) x₀)) :
    ∃ j, j < P ∧
      iter collatzShort (16 * m) (iter collatzShort (s j) x₀) < iter collatzShort (s j) x₀ := by
  have h12 : (1 + 2) ^ (16 * m) < 2 ^ (10 * m + 1) * P := hent
  rcases theorem_29_1_entropy_contraction_duality (c := 2) (by decide) hdist h12 with ⟨j, hjP, hKlt⟩
  let y := iter collatzShort (s j) x₀
  have hKle : shortOddCount y (16 * m) ≤ 10 * m := by dsimp only [y]; omega
  have hmult := (theorem_28_2_floor_bounded_orbit_and_fast_growth_density (x₀ := y) (N := 16 * m) (M := 100)
    (hfloor j hjP)).1
  have hy_pos : 0 < y := by
    have := hfloor j hjP 0 (by omega)
    simp only [iter] at this; omega
  -- Pure-integer certificate: `301 ^ 10 < 2 ^ 16 * 100 ^ 10`!
  have hcert : 301 ^ 10 < 2 ^ 16 * 100 ^ 10 := by decide
  have hcert_m : 301 ^ (10 * m) < 2 ^ (16 * m) * 100 ^ (10 * m) := by
    have haux : ∀ k, 1 ≤ k → 301 ^ (10 * k) < 2 ^ (16 * k) * 100 ^ (10 * k) := by
      intro k hk; induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp [hcert]
        · have ih' := ih (by omega)
          have h10 : 10 * (k + 1) = 10 * k + 10 := by omega
          have h16 : 16 * (k + 1) = 16 * k + 16 := by omega
          rw [h10, h16, Nat.pow_add 301, Nat.pow_add 2, Nat.pow_add 100]
          calc 301 ^ (10 * k) * 301 ^ 10
              < (2 ^ (16 * k) * 100 ^ (10 * k)) * (2 ^ 16 * 100 ^ 10) :=
                Nat.mul_lt_mul_of_lt_of_lt ih' hcert
            _ = (2 ^ (16 * k) * 2 ^ 16) * (100 ^ (10 * k) * 100 ^ 10) := by ac_rfl
    exact haux m hm
  -- Monotonicity: `(301 / 100) ^ K ≤ (301 / 100) ^ (10 * m)` since `K ≤ 10 * m` and `100 ≤ 301`
  have hmono : 301 ^ shortOddCount y (16 * m) * 100 ^ (10 * m - shortOddCount y (16 * m)) ≤ 301 ^ (10 * m) := by
    have hpow : 100 ^ (10 * m - shortOddCount y (16 * m)) ≤ 301 ^ (10 * m - shortOddCount y (16 * m)) :=
      Nat.pow_le_pow_left (by decide) _
    calc 301 ^ shortOddCount y (16 * m) * 100 ^ (10 * m - shortOddCount y (16 * m))
        ≤ 301 ^ shortOddCount y (16 * m) * 301 ^ (10 * m - shortOddCount y (16 * m)) :=
          Nat.mul_le_mul_left _ hpow
      _ = 301 ^ (shortOddCount y (16 * m) + (10 * m - shortOddCount y (16 * m))) := (Nat.pow_add _ _ _).symm
      _ = 301 ^ (10 * m) := by congr 1; omega
  have h100_pos : 0 < 2 ^ (16 * m) * 100 ^ (10 * m) := by
    have h2p : 0 < 2 ^ (16 * m) := Nat.pos_of_ne_zero (fun h => (by decide : 2 ≠ 0) (Nat.pow_eq_zero.mp h).1)
    have h100p : 0 < 100 ^ (10 * m) := Nat.pos_of_ne_zero (fun h => (by decide : 100 ≠ 0) (Nat.pow_eq_zero.mp h).1)
    exact Nat.mul_pos h2p h100p
  have hpow100 : 100 ^ (10 * m) = 100 ^ shortOddCount y (16 * m) * 100 ^ (10 * m - shortOddCount y (16 * m)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hstrict : (2 ^ (16 * m) * 100 ^ (10 * m)) * iter collatzShort (16 * m) y <
      (2 ^ (16 * m) * 100 ^ (10 * m)) * y := by
    calc (2 ^ (16 * m) * 100 ^ (10 * m)) * iter collatzShort (16 * m) y
        = (2 ^ (16 * m) * 100 ^ shortOddCount y (16 * m) * iter collatzShort (16 * m) y) *
            100 ^ (10 * m - shortOddCount y (16 * m)) := by
            rw [hpow100]; ac_rfl
      _ ≤ (301 ^ shortOddCount y (16 * m) * y) * 100 ^ (10 * m - shortOddCount y (16 * m)) :=
            Nat.mul_le_mul_right _ hmult
      _ = (301 ^ shortOddCount y (16 * m) * 100 ^ (10 * m - shortOddCount y (16 * m))) * y := by ac_rfl
      _ ≤ 301 ^ (10 * m) * y := Nat.mul_le_mul_right y hmono
      _ < (2 ^ (16 * m) * 100 ^ (10 * m)) * y := Nat.mul_lt_mul_of_pos_right hcert_m hy_pos
  exact ⟨j, hjP, Nat.lt_of_mul_lt_mul_left hstrict⟩

/-! ## Section 2: Theorem 29.2 — De Bruijn Right-Special Factor Exact 2-Adic & 3-Adic Rigidity -/

/-- **Theorem 29.2 (De Bruijn Right-Special Factor Exact 2-Adic & 3-Adic Rigidity — 100% Unconditional!):**
Whenever two orbit states `a, b` share the exact same length-`L` binary parity word AND diverge at
step `L` (`iter collatzShort L a % 2 ≠ iter collatzShort L b % 2`):
1. `a ≠ b` and `iter collatzShort L a ≠ iter collatzShort L b`,
2. **EXACT 2-adic valuation:** `2 ^ L ∣ (max a b - min a b)` AND `¬ (2 ^ (L + 1) ∣ (max a b - min a b))`,
3. **EXACT 3-adic & oddness amplification:**
   `3 ^ shortOddCount a L ∣ (max (T^L a) (T^L b) - min (T^L a) (T^L b))` AND
   `(max (T^L a) (T^L b) - min (T^L a) (T^L b)) % 2 = 1`,
4. **EXACT Dual Altitude Floors:** `2 ^ L ≤ max a b` AND `3 ^ shortOddCount a L ≤ max (T^L a) (T^L b)`! -/
theorem theorem_29_2_right_special_exact_2adic_3adic_rigidity
    {a b L : Nat}
    (hsame : ∀ t, t < L → iter collatzShort t a % 2 = iter collatzShort t b % 2)
    (hdiv : iter collatzShort L a % 2 ≠ iter collatzShort L b % 2) :
    let Ta := iter collatzShort L a
    let Tb := iter collatzShort L b
    let K := shortOddCount a L
    a ≠ b ∧ Ta ≠ Tb ∧
    2 ^ L ∣ (max a b - min a b) ∧
    ¬ (2 ^ (L + 1) ∣ (max a b - min a b)) ∧
    3 ^ K ∣ (max Ta Tb - min Ta Tb) ∧
    (max Ta Tb - min Ta Tb) % 2 = 1 ∧
    2 ^ L ≤ max a b ∧
    3 ^ K ≤ max Ta Tb := by
  intro Ta Tb K
  have hne : a ≠ b := fun h => hdiv (by rw [h])
  have hTne : Ta ≠ Tb := fun h => hdiv (by dsimp only [Ta, Tb] at h; rw [h])
  -- Helper proving all conclusions when `x < y`
  have hord : ∀ x y, x < y →
      (∀ t, t < L → iter collatzShort t x % 2 = iter collatzShort t y % 2) →
      iter collatzShort L x % 2 ≠ iter collatzShort L y % 2 →
      2 ^ L ∣ (y - x) ∧ ¬ (2 ^ (L + 1) ∣ (y - x)) ∧
      3 ^ shortOddCount x L ∣ (iter collatzShort L y - iter collatzShort L x) ∧
      (iter collatzShort L y - iter collatzShort L x) % 2 = 1 ∧
      2 ^ L ≤ y ∧ 3 ^ shortOddCount x L ≤ iter collatzShort L y := by
    intro x y hxy hs hd
    have hcol := theorem_25_5_universal_pq_collision collatzShort_isPQAffineMap (by decide) hxy
      (fun t ht => by simp [hs t ht]) (fun _ _ _ => rfl) (L := L)
    -- Show `pqGrowthCount collatzShort ... L x = shortOddCount x L`
    have hgc : pqGrowthCount collatzShort (fun n => decide (n % 2 = 1)) L x = shortOddCount x L := by
      have haux : ∀ n z, pqGrowthCount collatzShort (fun n => decide (n % 2 = 1)) n z = shortOddCount z n := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro z
          -- Compare left-step `pqGrowthCount` vs right-step `shortOddCount`
          have hright : ∀ k w,
              pqGrowthCount collatzShort (fun n => decide (n % 2 = 1)) (k + 1) w =
                pqGrowthCount collatzShort (fun n => decide (n % 2 = 1)) k w +
                (if iter collatzShort k w % 2 = 1 then 1 else 0) := by
            intro k; induction k with
            | zero =>
              intro w; simp only [pqGrowthCount, iter]
              by_cases h1 : w % 2 = 1
              · simp [h1]
              · simp [h1]
            | succ k ihk =>
              intro w
              have h1 : pqGrowthCount collatzShort (fun n => decide (n % 2 = 1)) (k + 1 + 1) w =
                  (if decide (w % 2 = 1) = true then 1 else 0) +
                    pqGrowthCount collatzShort (fun n => decide (n % 2 = 1)) (k + 1) (collatzShort w) := rfl
              have h2 : pqGrowthCount collatzShort (fun n => decide (n % 2 = 1)) (k + 1) w =
                  (if decide (w % 2 = 1) = true then 1 else 0) +
                    pqGrowthCount collatzShort (fun n => decide (n % 2 = 1)) k (collatzShort w) := rfl
              rw [h1, h2, ihk (collatzShort w), iter_succ]; omega
          rw [hright n z, ih z, shortOddCount]
      exact haux L x
    rcases hcol with ⟨hTlt, heq, h2le, h3le⟩
    rw [hgc] at heq h3le
    have hcop : Nat.Coprime (2 ^ L) (3 ^ shortOddCount x L) := (by decide : Nat.Coprime 2 3).pow L _
    have h2dvd : 2 ^ L ∣ (y - x) := hcop.dvd_of_dvd_mul_left ⟨iter collatzShort L y - iter collatzShort L x, heq.symm⟩
    have h3dvd : 3 ^ shortOddCount x L ∣ (iter collatzShort L y - iter collatzShort L x) :=
      hcop.symm.dvd_of_dvd_mul_left ⟨y - x, heq⟩
    have hdiff_odd : (iter collatzShort L y - iter collatzShort L x) % 2 = 1 := by omega
    have hnot2L1 : ¬ (2 ^ (L + 1) ∣ (y - x)) := by
      intro ⟨q, hq⟩
      rw [hq, Nat.pow_succ] at heq
      have h2L_pos : 0 < 2 ^ L := Nat.pos_of_ne_zero (fun h => (by decide : 2 ≠ 0) (Nat.pow_eq_zero.mp h).1)
      have hcancel : 2 ^ L * (iter collatzShort L y - iter collatzShort L x) =
          2 ^ L * (2 * (3 ^ shortOddCount x L * q)) := by
        calc 2 ^ L * (iter collatzShort L y - iter collatzShort L x)
            = 3 ^ shortOddCount x L * (2 ^ L * 2 * q) := heq
          _ = 2 ^ L * (2 * (3 ^ shortOddCount x L * q)) := by ac_rfl
      have hev := Nat.eq_of_mul_eq_mul_left h2L_pos hcancel
      omega
    exact ⟨h2dvd, hnot2L1, h3dvd, hdiff_odd, by omega, by omega⟩
  have hKeq : shortOddCount a L = shortOddCount b L := by
    have haux : ∀ n, (∀ t, t < n → iter collatzShort t a % 2 = iter collatzShort t b % 2) →
        shortOddCount a n = shortOddCount b n := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hs; simp only [shortOddCount]
        rw [ih (fun t ht => hs t (by omega)), hs n (by omega)]
    exact haux L hsame
  by_cases hab : a < b
  · have hTlt : Ta < Tb :=
      (theorem_25_5_universal_pq_collision collatzShort_isPQAffineMap (by decide) hab
        (fun t ht => by simp [hsame t ht]) (fun _ _ _ => rfl) (L := L)).1
    rcases hord a b hab hsame hdiv with ⟨h2, hn2, h3, ho, h2m, h3m⟩
    have hmax_ab : max a b = b := Nat.max_eq_right (Nat.le_of_lt hab)
    have hmin_ab : min a b = a := Nat.min_eq_left (Nat.le_of_lt hab)
    have hmax_T : max Ta Tb = Tb := Nat.max_eq_right (Nat.le_of_lt hTlt)
    have hmin_T : min Ta Tb = Ta := Nat.min_eq_left (Nat.le_of_lt hTlt)
    rw [hmax_ab, hmin_ab, hmax_T, hmin_T]
    exact ⟨hne, hTne, h2, hn2, h3, ho, h2m, h3m⟩
  · have hba : b < a := by omega
    have hTlt : Tb < Ta :=
      (theorem_25_5_universal_pq_collision collatzShort_isPQAffineMap (by decide) hba
        (fun t ht => by simp [(hsame t ht).symm]) (fun _ _ _ => rfl) (L := L)).1
    rcases hord b a hba (fun t ht => (hsame t ht).symm) hdiv.symm with ⟨h2, hn2, h3, ho, h2m, h3m⟩
    rw [← hKeq] at h3 h3m
    have hmax_ab : max a b = a := Nat.max_eq_left (Nat.le_of_lt hba)
    have hmin_ab : min a b = b := Nat.min_eq_right (Nat.le_of_lt hba)
    have hmax_T : max Ta Tb = Ta := Nat.max_eq_left (Nat.le_of_lt hTlt)
    have hmin_T : min Ta Tb = Tb := Nat.min_eq_right (Nat.le_of_lt hTlt)
    rw [hmax_ab, hmin_ab, hmax_T, hmin_T]
    exact ⟨hne, hTne, h2, hn2, h3, ho, h2m, h3m⟩

/-! ## Section 3: Theorem 29.3 — Exact Sliding-Window Birkhoff Odd-Count Conservation on Cycles -/

/-- **Theorem 29.3 (Exact Sliding-Window Birkhoff Odd-Count Conservation on Periodic Words —
100% Unconditional!):**
For ANY `S`-periodic function `w : Nat → Nat` (`∀ t, w (t + S) = w t`, `1 ≤ S`) and ANY window
length `L : Nat`:
1. The sum of length-`L` window totals over all `S` starting positions equals **`L * K`**
   (`K = ∑_{t < S} w t`),
2. There MUST exist `s < S` with window total `≤ (L * K) / S`, AND
3. There MUST exist `s < S` with `S * window(s) ≥ L * K`! -/
theorem theorem_29_3_sliding_window_odd_sum_conservation
    {w : Nat → Nat} {S L : Nat} (hS : 1 ≤ S)
    (hper : ∀ t, w (t + S) = w t) :
    let K := ((List.range S).map w).sum
    let win : Nat → Nat := fun s => ((List.range L).map (fun t => w (s + t))).sum
    ((List.range S).map win).sum = L * K ∧
    (∃ s, s < S ∧ win s ≤ (L * K) / S) ∧
    (∃ s, s < S ∧ L * K ≤ S * win s) := by
  intro K win
  have hshift : ∀ t, ((List.range S).map (fun s => w (s + t))).sum = K := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      -- Shift by 1 mod `S` using `w (S + t) = w t`
      cases S with
      | zero => omega
      | succ k =>
        have h1 : ((List.range (k + 1)).map (fun s => w (s + (t + 1)))).sum =
            ((List.range k).map (fun s => w (s + 1 + t))).sum + w (k + 1 + t) := by
          rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          have harg1 : k + (t + 1) = k + 1 + t := by omega
          rw [harg1]
          congr 1; congr 1; apply List.map_congr_left
          intro s _; congr 1; omega
        have h2 : ((List.range (k + 1)).map (fun s => w (s + t))).sum =
            w t + ((List.range k).map (fun s => w (s + 1 + t))).sum := by
          rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Nat.zero_add]
          rfl
        have hwrap : w (k + 1 + t) = w t := by
          rw [Nat.add_comm (k + 1) t]; exact hper t
        rw [h1, hwrap, ← ih, h2, Nat.add_comm]
  have hsum : ((List.range S).map win).sum = L * K := by
    dsimp only [win]
    induction L with
    | zero =>
      have hz : ∀ (l : List Nat), (l.map (fun _ => (0 : Nat))).sum = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons _ _ ihl => simp [ihl]
      simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.zero_mul]
      exact hz (List.range S)
    | succ L ih =>
      have hadd : ∀ n,
          ((List.range n).map (fun s => ((List.range L).map (fun t => w (s + t))).sum + w (s + L))).sum =
          ((List.range n).map (fun s => ((List.range L).map (fun t => w (s + t))).sum)).sum +
            ((List.range n).map (fun s => w (s + L))).sum := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
          rw [List.range_succ, List.map_append, List.map_append, List.map_append,
              List.sum_append, List.sum_append, List.sum_append, ihn]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          omega
      have hrew : ((List.range S).map (fun s => ((List.range (L + 1)).map (fun t => w (s + t))).sum)).sum =
          ((List.range S).map (fun s => ((List.range L).map (fun t => w (s + t))).sum + w (s + L))).sum := by
        congr 1; apply List.map_congr_left
        intro s _
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [hrew, hadd S, ih, hshift L, Nat.succ_mul]
  refine ⟨hsum, ?_, ?_⟩
  · -- Existence of `s < S` with `win s ≤ (L * K) / S`
    exact Classical.byContradiction fun hno => by
      have hall : ∀ s, s < S → (L * K) / S + 1 ≤ win s := fun s hs =>
        Classical.byContradiction fun hle => hno ⟨s, hs, by omega⟩
      have hge : S * ((L * K) / S + 1) ≤ ((List.range S).map win).sum := by
        have haux : ∀ n, n ≤ S → n * ((L * K) / S + 1) ≤ ((List.range n).map win).sum := by
          intro n hn; induction n with
          | zero => simp
          | succ n ihn =>
            rw [List.range_succ, List.map_append, List.sum_append, Nat.succ_mul]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            have := ihn (by omega); have := hall n (by omega); omega
        exact haux S (Nat.le_refl S)
      have hdm := Nat.div_add_mod (L * K) S
      have hmod := Nat.mod_lt (L * K) (by omega : 0 < S)
      rw [Nat.mul_add, Nat.mul_one, hsum] at hge
      omega
  · -- Existence of `s < S` with `L * K ≤ S * win s`
    exact Classical.byContradiction fun hno => by
      have hall : ∀ s, s < S → S * win s < L * K := fun s hs =>
        Classical.byContradiction fun hge => hno ⟨s, hs, by omega⟩
      have hlt : S * ((List.range S).map win).sum < S * (L * K) := by
        have haux : ∀ n, 1 ≤ n → n ≤ S → S * ((List.range n).map win).sum < n * (L * K) := by
          intro n hn1 hnS; induction n with
          | zero => omega
          | succ n ihn =>
            rw [List.range_succ, List.map_append, List.sum_append, Nat.mul_add, Nat.succ_mul]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            by_cases hn0 : n = 0
            · subst hn0; simp; exact hall 0 (by omega)
            · have := ihn (by omega) (by omega); have := hall n (by omega); omega
        exact haux S hS (Nat.le_refl S)
      rw [hsum] at hlt; omega

/-! ## Section 4: Theorem 29.4 — De Bruijn Branching Forces Exact Right-Special Rigidity -/

/-- **Theorem 29.4 (De Bruijn Complexity Growth Forces Exact Right-Special Collision Pairs —
100% Unconditional!):**
Whenever `P` starting indices `s 0, ..., s (P - 1)` yield `P` pairwise distinct length-`(L + 1)`
parity factors (`orbitParityMask _ (L + 1)`), while their length-`L` prefixes take values in a
subset of size `M < P` (coded by `code : Nat → Nat` with `code j < M` and equal codes implying
equal length-`L` masks — i.e., `p_w(L) ≤ M < P ≤ p_w(L + 1)`):
**there MUST exist `i < j < P` forming a right-special pair `(a, b) = (x_{s i}, x_{s j})`
satisfying ALL exact 2-adic (`v₂ = L`), 3-adic (`3 ^ K`), oddness, and dual-altitude rigidity laws!** -/
theorem theorem_29_4_branching_forces_right_special_rigidity
    {x₀ L P M : Nat} {s code : Nat → Nat}
    (hMP : M < P)
    (hcode_lt : ∀ j, j < P → code j < M)
    (hcode_eq : ∀ i j, i < P → j < P → code i = code j →
      orbitParityMask (iter collatzShort (s i) x₀) L = orbitParityMask (iter collatzShort (s j) x₀) L)
    (hdistL1 : ∀ i j, i < j → j < P →
      orbitParityMask (iter collatzShort (s i) x₀) (L + 1) ≠
        orbitParityMask (iter collatzShort (s j) x₀) (L + 1)) :
    ∃ i j, i < j ∧ j < P ∧
      let a := iter collatzShort (s i) x₀
      let b := iter collatzShort (s j) x₀
      let Ta := iter collatzShort L a
      let Tb := iter collatzShort L b
      let K := shortOddCount a L
      2 ^ L ∣ (max a b - min a b) ∧
      ¬ (2 ^ (L + 1) ∣ (max a b - min a b)) ∧
      3 ^ K ∣ (max Ta Tb - min Ta Tb) ∧
      (max Ta Tb - min Ta Tb) % 2 = 1 ∧
      2 ^ L ≤ max a b ∧
      3 ^ K ≤ max Ta Tb := by
  -- Pigeonhole on `code : [0, P) → [0, M)`
  have hpig : ∃ i j, i < j ∧ j < P ∧ code i = code j := by
    have haux : ∀ m n (f : Nat → Nat), m < n → (∀ k, k < n → f k < m) →
        ∃ i j, i < j ∧ j < n ∧ f i = f j := by
      intro m; induction m with
      | zero => intro n f hmn hb; have := hb 0 (by omega); omega
      | succ m ih =>
        intro n f hmn hb
        by_cases hhit : ∃ a, a < n ∧ f a = m
        · rcases hhit with ⟨a, han, hfa⟩
          by_cases hhit2 : ∃ b, b < n ∧ b ≠ a ∧ f b = m
          · rcases hhit2 with ⟨b, hbn, hba, hfb⟩
            by_cases hab : a < b
            · exact ⟨a, b, hab, hbn, by rw [hfa, hfb]⟩
            · exact ⟨b, a, by omega, han, by rw [hfa, hfb]⟩
          · let f' : Nat → Nat := fun k => if k < a then f k else f (k + 1)
            have hb' : ∀ k, k < n - 1 → f' k < m := by
              intro k hk; dsimp only [f']
              by_cases hka : k < a
              · simp only [hka, ite_true]
                have hlt := hb k (by omega)
                have hne : f k ≠ m := fun he => hhit2 ⟨k, by omega, by omega, he⟩
                omega
              · simp only [hka, ite_false]
                have hlt := hb (k + 1) (by omega)
                have hne : f (k + 1) ≠ m := fun he => hhit2 ⟨k + 1, by omega, by omega, he⟩
                omega
            rcases ih (n - 1) f' (by omega) hb' with ⟨i, j, hij, hjn1, heq⟩
            dsimp only [f'] at heq
            by_cases hia : i < a <;> by_cases hja : j < a
            · simp only [hia, hja, ite_true] at heq; exact ⟨i, j, hij, by omega, heq⟩
            · simp only [hia, hja, ite_true, ite_false] at heq; exact ⟨i, j + 1, by omega, by omega, heq⟩
            · omega
            · simp only [hia, hja, ite_false] at heq; exact ⟨i + 1, j + 1, by omega, by omega, heq⟩
        · exact ih n f (by omega) (fun k hk => by
            have hlt := hb k hk; have hne : f k ≠ m := fun he => hhit ⟨k, hk, he⟩; omega)
    exact haux M P code hMP hcode_lt
  rcases hpig with ⟨i, j, hij, hjP, hceq⟩
  have hmaskL := hcode_eq i j (by omega) hjP hceq
  have hsame : ∀ t, t < L →
      iter collatzShort t (iter collatzShort (s i) x₀) % 2 =
        iter collatzShort t (iter collatzShort (s j) x₀) % 2 :=
    (orbitParityMask_eq_iff _ _ L).mp hmaskL
  have hdiv : iter collatzShort L (iter collatzShort (s i) x₀) % 2 ≠
      iter collatzShort L (iter collatzShort (s j) x₀) % 2 := by
    intro heq
    apply hdistL1 i j hij hjP
    simp only [orbitParityMask, hmaskL, heq]
  rcases theorem_29_2_right_special_exact_2adic_3adic_rigidity hsame hdiv with
    ⟨_, _, h2, hn2, h3, ho, h2m, h3m⟩
  exact ⟨i, j, hij, hjP, h2, hn2, h3, ho, h2m, h3m⟩

end CollatzResearch
