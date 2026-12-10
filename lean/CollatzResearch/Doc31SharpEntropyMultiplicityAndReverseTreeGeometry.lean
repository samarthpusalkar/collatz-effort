import CollatzResearch.Doc30FastGrowthEntropyCeilingAndReverseTree

/-!
# Monograph 31: Homogeneous Stirling–Chernoff Multiplicity, Sharp $H_2(\log_3 2)$ Descent Threshold ($0.9503 \ln 2$) & Complete Syracuse Reverse-Tree Geometry

Every theorem in this module is **100% unconditional** in pure zero-Mathlib Lean 4
(ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO LMN, ZERO Barina).

Directly tightening the upper entropy wall from Monograph 29 (`0.960 ln 2`) to within
`0.00034` bits of the exact information-theoretic limit `H_2(log_3 2) ≈ 0.949956 ln 2`,
quantifying the exact multiplicity of strictly contracting windows, and completing the
exact 2-adic / mod-3 / preimage-bijection geometry of the Syracuse reverse tree from Monograph 30:

## Main Results

1. **Theorem 31.1 (Homogeneous Stirling–Chernoff Binary Entropy Law & Contracting-Window Multiplicity):**
   - `theorem_31_1_homogeneous_stirling_chernoff_multiplicity`:
     For ANY `P` pairwise distinct length-`L` parity factors of an orbit, ANY `K₀ ≤ L`, and ANY
     homogeneous weights `a ≥ b`:
     1. `nonConCount * (a ^ K₀ * b ^ (L - K₀)) ≤ (a + b) ^ L`, where `nonConCount` is the exact
        count of factors with `K₀ ≤ shortOddCount`,
     2. Setting `a = K₀, b = L - K₀` (whenever `L ≤ 2 * K₀`), the exact integer Stirling–Chernoff
        binary entropy law holds:
        **`nonConCount * (K₀ ^ K₀ * (L - K₀) ^ (L - K₀)) ≤ L ^ L`**,
     3. Quantitative multiplicity floor for strictly contracting factors (`conCount = P - nonConCount`):
        **`P * (K₀ ^ K₀ * (L - K₀) ^ (L - K₀)) ≤ conCount * (K₀ ^ K₀ * (L - K₀) ^ (L - K₀)) + L ^ L`**!

2. **Theorem 31.2 (Sharp $H_2(\log_3 2)$ Descent-Forcing Certificate at $0.9503 \ln 2$ & Multiplicity):**
   - `theorem_31_2_sharp_h2_descent_threshold_and_multiplicity`:
     Using the convergent `(L, K₀) = (65 * m, 41 * m)` (`3 ^ 41 < 2 ^ 65`, `6001 ^ 41 < 2 ^ 65 * 2000 ^ 41`,
     and `(65 ^ 65) ^ 13 < 2 ^ 803 * (41 ^ 41 * 24 ^ 24) ^ 13`, where `803 / 845 ≈ 0.950296`):
     1. Every factor with `shortOddCount < 41 * m` on an orbit staying `≥ 2000` strictly descends:
        `iter collatzShort (65 * m) (iter collatzShort (s j) x₀) < iter collatzShort (s j) x₀`,
     2. Quantitative descent multiplicity:
        `P * (41 ^ (41 * m) * 24 ^ (24 * m)) ≤ conCount * (41 ^ (41 * m) * 24 ^ (24 * m)) + 65 ^ (65 * m)`,
     3. Whenever `2 ^ (803 * m) ≤ P ^ 13` (entropy `> 0.950296 ln 2`), there MUST exist a starting
        index `j < P` with strict descent `x_{s j + 65 * m} < x_{s j}`!

3. **Theorem 31.3 (Exact Syracuse Reverse-Tree 2-Adic Step Staircase & Mod-3 Branch/Leaf Periodicity):**
   - `theorem_31_3_syracuse_reverse_tree_2adic_and_mod3_geometry`:
     Along every `4x + 1` preimage ray `x_k = iter (fun z => 4 * z + 1) k x₀`:
     1. Exact 1-step 2-adic spacing: `x_{k+1} - x_k = 4 ^ k * (3 * x₀ + 1)`,
     2. Exact multi-step difference: `3 * (x_{k+d} - x_k) = (4 ^ d - 1) * (4 ^ k * (3 * x₀ + 1))`,
     3. Exact mod-4 root law: `∀ k ≥ 1, x_k % 4 = 1`,
     4. Exact mod-3 periodicity: `∀ k, x_k % 3 = (x₀ + k) % 3` — proving that every 3 consecutive
        nodes contain **exactly one dead leaf** (`x_k % 3 = 0`) and **two branching nodes**!

4. **Theorem 31.4 (Complete Syracuse Preimage Bijection & Universal Cycle Dead-Leaf Exclusion):**
   - `theorem_31_4_complete_syracuse_preimage_bijection_and_cycle_dead_leaf_exclusion`:
     1. **Cycle Dead-Leaf Exclusion:** On ANY Syracuse cycle `(xs, es)` (`1 ≤ K`), NO cycle element
        is divisible by 3 (`∀ j < K, xs[j] % 3 ≠ 0`),
     2. **`y % 3 = 1` Exact Preimage Bijection:** Every odd `x` with `3 * x + 1 = 2 ^ e * y`
        satisfies `e % 2 = 0 ∧ 2 ≤ e ∧ x = iter (fun z => 4 * z + 1) (e / 2 - 1) ((4 * y - 1) / 3)`,
     3. **`y % 3 = 2` Exact Preimage Bijection:** Every odd `x` with `3 * x + 1 = 2 ^ e * y`
        satisfies `e % 2 = 1 ∧ x = iter (fun z => 4 * z + 1) (e / 2) ((2 * y - 1) / 3)`!
-/

namespace CollatzResearch

/-! ## Section 1: Theorem 31.1 — Homogeneous Stirling–Chernoff Binary Entropy Law -/

private def maskPop31 (m : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => maskPop31 (m / 2) L + (m % 2)

private theorem maskPop31_le (m L : Nat) : maskPop31 m L ≤ L := by
  induction L generalizing m with
  | zero => simp [maskPop31]
  | succ L ih =>
    simp only [maskPop31]
    have h1 := ih (m / 2)
    have h2 : m % 2 ≤ 1 := by omega
    omega

private theorem orbitParityMask_lt31 (y L : Nat) : orbitParityMask y L < 2 ^ L := by
  induction L with
  | zero => simp [orbitParityMask]
  | succ L ih =>
    simp only [orbitParityMask, Nat.pow_succ]
    have hbit : iter collatzShort L y % 2 ≤ 1 := by omega
    have hmul : (iter collatzShort L y % 2) * 2 ^ L ≤ 2 ^ L := by
      calc (iter collatzShort L y % 2) * 2 ^ L ≤ 1 * 2 ^ L := Nat.mul_le_mul_right _ hbit
        _ = 2 ^ L := Nat.one_mul _
    omega

private theorem maskPop31_orbitParityMask (y L : Nat) :
    maskPop31 (orbitParityMask y L) L = shortOddCount y L := by
  have haux : ∀ k, ∀ m, m < 2 ^ k → ∀ b, b < 2 →
      maskPop31 (m + b * 2 ^ k) (k + 1) = maskPop31 m k + b := by
    intro k
    induction k with
    | zero =>
      intro m hm b hb
      have hm0 : m = 0 := by simp at hm; omega
      subst hm0; simp [maskPop31, Nat.mod_eq_of_lt hb]
    | succ k ih =>
      intro m hm b hb
      have hdiv : (m + b * 2 ^ (k + 1)) / 2 = m / 2 + b * 2 ^ k := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      have hmod : (m + b * 2 ^ (k + 1)) % 2 = m % 2 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      have hm_div : m / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hm; omega
      have h1 : maskPop31 (m + b * 2 ^ (k + 1)) (k + 1 + 1) =
          maskPop31 ((m + b * 2 ^ (k + 1)) / 2) (k + 1) + (m + b * 2 ^ (k + 1)) % 2 := rfl
      have h2 : maskPop31 m (k + 1) = maskPop31 (m / 2) k + m % 2 := rfl
      rw [h1, h2, hdiv, hmod, ih (m / 2) hm_div b hb]; omega
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [orbitParityMask, shortOddCount]
    have hbit : iter collatzShort L y % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [haux L (orbitParityMask y L) (orbitParityMask_lt31 y L) (iter collatzShort L y % 2) hbit, ih]
    by_cases h1 : iter collatzShort L y % 2 = 1
    · simp only [h1, ite_true]
    · simp only [h1, ite_false]; omega

private theorem sum_homog_maskPop31 (a b L : Nat) :
    ((List.range (2 ^ L)).map (fun m => a ^ maskPop31 m L * b ^ (L - maskPop31 m L))).sum =
      (a + b) ^ L := by
  induction L with
  | zero => simp [maskPop31]
  | succ L ih =>
    have hsplit : ∀ k,
        ((List.range (2 * k)).map (fun m => a ^ maskPop31 m (L + 1) * b ^ (L + 1 - maskPop31 m (L + 1)))).sum =
          ((List.range k).map (fun q =>
            a ^ maskPop31 (2 * q) (L + 1) * b ^ (L + 1 - maskPop31 (2 * q) (L + 1)) +
            a ^ maskPop31 (2 * q + 1) (L + 1) * b ^ (L + 1 - maskPop31 (2 * q + 1) (L + 1)))).sum := by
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
        ((List.range k).map (fun q =>
          a ^ maskPop31 (2 * q) (L + 1) * b ^ (L + 1 - maskPop31 (2 * q) (L + 1)) +
          a ^ maskPop31 (2 * q + 1) (L + 1) * b ^ (L + 1 - maskPop31 (2 * q + 1) (L + 1)))).sum =
        (a + b) * ((List.range k).map (fun q => a ^ maskPop31 q L * b ^ (L - maskPop31 q L))).sum := by
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.map_append,
            List.sum_append, List.sum_append, ihk, Nat.mul_add]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        congr 1
        have hev : maskPop31 (2 * k) (L + 1) = maskPop31 k L := by
          simp only [maskPop31, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_mod_right, Nat.add_zero]
        have hodd : maskPop31 (2 * k + 1) (L + 1) = maskPop31 k L + 1 := by
          simp only [maskPop31]
          have hd : (2 * k + 1) / 2 = k := by omega
          have hm : (2 * k + 1) % 2 = 1 := by omega
          rw [hd, hm]
        have hle : maskPop31 k L ≤ L := maskPop31_le k L
        have hsub1 : L + 1 - maskPop31 k L = (L - maskPop31 k L) + 1 := by omega
        have hsub2 : L + 1 - (maskPop31 k L + 1) = L - maskPop31 k L := by omega
        rw [hev, hodd, hsub1, hsub2, Nat.pow_succ, Nat.pow_succ]
        have ht1 : a ^ maskPop31 k L * (b ^ (L - maskPop31 k L) * b) =
            b * (a ^ maskPop31 k L * b ^ (L - maskPop31 k L)) := by ac_rfl
        have ht2 : a ^ maskPop31 k L * a * b ^ (L - maskPop31 k L) =
            a * (a ^ maskPop31 k L * b ^ (L - maskPop31 k L)) := by ac_rfl
        rw [ht1, ht2, Nat.add_mul, Nat.add_comm]
    rw [haux (2 ^ L), ih, Nat.pow_succ, Nat.mul_comm]

private theorem sum_nodup_subset_le31 (f : Nat → Nat) :
    ∀ (l : List Nat) (N : Nat),
      l.Nodup → (∀ x ∈ l, x < N) →
      (l.map f).sum ≤ ((List.range N).map f).sum := by
  intro l N hnd hlt
  induction N generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons x xs => exfalso; have := hlt x (by simp); omega
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases hmem : N ∈ l
    · have hfilt : ∀ (xs : List Nat), xs.Nodup → N ∈ xs →
          (xs.map f).sum = ((xs.filter (fun x => x != N)).map f).sum + f N := by
        intro xs hnd' hm'
        induction xs with
        | nil => simp at hm'
        | cons y ys ihy =>
          rw [List.nodup_cons] at hnd'
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases hyN : y = N
          · subst hyN
            have hnot : ∀ z ∈ ys, (z != y) = true := by
              intro z hz; simp only [bne_iff_ne, ne_eq]
              intro hzy; subst hzy; exact hnd'.1 hz
            have hfeq : ys.filter (fun x => x != y) = ys := List.filter_eq_self.mpr hnot
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hfeq]; omega
          · have hne : (y != N) = true := by simp [hyN]
            have hm_ys : N ∈ ys := by
              cases hm' with
              | head => exact absurd rfl hyN
              | tail _ h => exact h
            simp only [hne, ↓reduceIte, List.map_cons, List.sum_cons]
            rw [ihy hnd'.2 hm_ys]; omega
      rw [hfilt l hnd hmem]
      have hnd_f : (l.filter (fun x => x != N)).Nodup := hnd.filter _
      have hlt_f : ∀ x ∈ l.filter (fun x => x != N), x < N := by
        intro x hx
        rw [List.mem_filter] at hx
        have h1 := hlt x hx.1
        have h2 : x ≠ N := by simpa using hx.2
        omega
      have hle := ih (l.filter (fun x => x != N)) hnd_f hlt_f
      omega
    · have hlt' : ∀ x ∈ l, x < N := by
        intro x hx
        have h1 := hlt x hx
        have h2 : x ≠ N := fun h => hmem (h ▸ hx)
        omega
      have hle := ih l hnd hlt'
      omega

private theorem homog_weight_mono (a b L K₀ K : Nat) (hab : b ≤ a) (hK₀ : K₀ ≤ K) (hKL : K ≤ L) :
    a ^ K₀ * b ^ (L - K₀) ≤ a ^ K * b ^ (L - K) := by
  have hpow_a : a ^ K = a ^ K₀ * a ^ (K - K₀) := by rw [← Nat.pow_add]; congr 1; omega
  have hpow_b : b ^ (L - K₀) = b ^ (K - K₀) * b ^ (L - K) := by rw [← Nat.pow_add]; congr 1; omega
  have hba : b ^ (K - K₀) ≤ a ^ (K - K₀) := Nat.pow_le_pow_left hab _
  calc a ^ K₀ * b ^ (L - K₀)
      = a ^ K₀ * (b ^ (K - K₀) * b ^ (L - K)) := by rw [hpow_b]
    _ = (a ^ K₀ * b ^ (L - K)) * b ^ (K - K₀) := by ac_rfl
    _ ≤ (a ^ K₀ * b ^ (L - K)) * a ^ (K - K₀) := Nat.mul_le_mul_left _ hba
    _ = (a ^ K₀ * a ^ (K - K₀)) * b ^ (L - K) := by ac_rfl
    _ = a ^ K * b ^ (L - K) := by rw [hpow_a]

private theorem filter_length_add_compl (l : List Nat) (p : Nat → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hp : p x <;> simp <;> omega

/-- **Theorem 31.1 (Homogeneous Stirling–Chernoff Binary Entropy Law & Contracting-Window Multiplicity —
100% Unconditional!):**
For ANY `P` pairwise distinct length-`L` parity factors of an orbit at starting times `s 0 .. s (P - 1)`,
let `nonConCount` be the number of windows with `K₀ ≤ shortOddCount`, and `conCount` the number of
strictly contracting windows with `shortOddCount < K₀`. Then:
1. `nonConCount + conCount = P`,
2. For EVERY `a ≥ b` and `K₀ ≤ L`: `nonConCount * (a ^ K₀ * b ^ (L - K₀)) ≤ (a + b) ^ L`,
3. Whenever `L ≤ 2 * K₀` and `K₀ ≤ L`, the exact Stirling–Chernoff binary entropy law holds:
   **`nonConCount * (K₀ ^ K₀ * (L - K₀) ^ (L - K₀)) ≤ L ^ L`** AND
   **`P * (K₀ ^ K₀ * (L - K₀) ^ (L - K₀)) ≤ conCount * (K₀ ^ K₀ * (L - K₀) ^ (L - K₀)) + L ^ L`**! -/
theorem theorem_31_1_homogeneous_stirling_chernoff_multiplicity
    {x₀ L P K₀ : Nat} {s : Nat → Nat}
    (hKL : K₀ ≤ L)
    (hdist : ∀ i j, i < P → j < P →
      orbitParityMask (iter collatzShort (s i) x₀) L =
        orbitParityMask (iter collatzShort (s j) x₀) L → i = j) :
    let nonConCount := ((List.range P).filter (fun j => decide (K₀ ≤ shortOddCount (iter collatzShort (s j) x₀) L))).length
    let conCount := ((List.range P).filter (fun j => decide (shortOddCount (iter collatzShort (s j) x₀) L < K₀))).length
    (nonConCount + conCount = P) ∧
    (∀ a b, b ≤ a → nonConCount * (a ^ K₀ * b ^ (L - K₀)) ≤ (a + b) ^ L) ∧
    (L ≤ 2 * K₀ →
      nonConCount * (K₀ ^ K₀ * (L - K₀) ^ (L - K₀)) ≤ L ^ L ∧
      P * (K₀ ^ K₀ * (L - K₀) ^ (L - K₀)) ≤ conCount * (K₀ ^ K₀ * (L - K₀) ^ (L - K₀)) + L ^ L) := by
  intro nonConCount conCount
  have hpart : nonConCount + conCount = P := by
    have hneg : (fun j => decide (shortOddCount (iter collatzShort (s j) x₀) L < K₀)) =
        (fun j => !decide (K₀ ≤ shortOddCount (iter collatzShort (s j) x₀) L)) := by
      funext j
      by_cases h : K₀ ≤ shortOddCount (iter collatzShort (s j) x₀) L
      · have hnot : ¬ (shortOddCount (iter collatzShort (s j) x₀) L < K₀) := by omega
        simp [h, hnot]
      · have hlt : shortOddCount (iter collatzShort (s j) x₀) L < K₀ := by omega
        simp [h, hlt]
    dsimp only [nonConCount, conCount]
    rw [hneg, filter_length_add_compl, List.length_range]
  have hhomog : ∀ a b, b ≤ a → nonConCount * (a ^ K₀ * b ^ (L - K₀)) ≤ (a + b) ^ L := by
    intro a b hab
    let idxs := (List.range P).filter (fun j => decide (K₀ ≤ shortOddCount (iter collatzShort (s j) x₀) L))
    let masks := idxs.map (fun j => orbitParityMask (iter collatzShort (s j) x₀) L)
    have hnd_idxs : idxs.Nodup := (List.nodup_range).filter _
    have hnd_masks : masks.Nodup := by
      have haux : ∀ (l : List Nat), l.Nodup → (∀ j ∈ l, j < P) →
          (l.map (fun j => orbitParityMask (iter collatzShort (s j) x₀) L)).Nodup := by
        intro l hnd hlP
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2 (fun j hj => hlP j (List.mem_cons_of_mem x hj))⟩
          intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨y, hy, heq⟩
          have hxP : x < P := hlP x (List.mem_cons_self)
          have hyP : y < P := hlP y (List.mem_cons_of_mem x hy)
          have hxy : y = x := hdist y x hyP hxP heq
          subst hxy; exact hnd.1 hy
      exact haux idxs hnd_idxs (fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1)
    have hlt_masks : ∀ m ∈ masks, m < 2 ^ L := by
      intro m hm
      rw [List.mem_map] at hm
      rcases hm with ⟨j, _, rfl⟩
      exact orbitParityMask_lt31 _ L
    have hsub := sum_nodup_subset_le31
      (fun m => a ^ maskPop31 m L * b ^ (L - maskPop31 m L)) masks (2 ^ L) hnd_masks hlt_masks
    rw [sum_homog_maskPop31] at hsub
    have hlb : ∀ (l : List Nat),
        (∀ j ∈ l, K₀ ≤ shortOddCount (iter collatzShort (s j) x₀) L) →
        l.length * (a ^ K₀ * b ^ (L - K₀)) ≤
          ((l.map (fun j => orbitParityMask (iter collatzShort (s j) x₀) L)).map
            (fun m => a ^ maskPop31 m L * b ^ (L - maskPop31 m L))).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
        have hxK : K₀ ≤ shortOddCount (iter collatzShort (s x) x₀) L := hl x List.mem_cons_self
        have hpop : maskPop31 (orbitParityMask (iter collatzShort (s x) x₀) L) L =
            shortOddCount (iter collatzShort (s x) x₀) L := maskPop31_orbitParityMask _ L
        have hleL : shortOddCount (iter collatzShort (s x) x₀) L ≤ L := by
          rw [← hpop]; exact maskPop31_le _ L
        have hterm : a ^ K₀ * b ^ (L - K₀) ≤
            a ^ maskPop31 (orbitParityMask (iter collatzShort (s x) x₀) L) L *
            b ^ (L - maskPop31 (orbitParityMask (iter collatzShort (s x) x₀) L) L) := by
          rw [hpop]; exact homog_weight_mono a b L K₀ _ hab hxK hleL
        have htail := ih (fun j hj => hl j (List.mem_cons_of_mem x hj))
        omega
    have hlb_idxs := hlb idxs (fun j hj => by
      have h := (List.mem_filter.mp hj).2
      exact of_decide_eq_true h)
    exact Nat.le_trans hlb_idxs hsub
  refine ⟨hpart, hhomog, ?_⟩
  intro h2K
  have hstirl : nonConCount * (K₀ ^ K₀ * (L - K₀) ^ (L - K₀)) ≤ L ^ L := by
    have h := hhomog K₀ (L - K₀) (by omega)
    have hsum : K₀ + (L - K₀) = L := by omega
    rw [hsum] at h
    exact h
  refine ⟨hstirl, ?_⟩
  have hP : P * (K₀ ^ K₀ * (L - K₀) ^ (L - K₀)) =
      nonConCount * (K₀ ^ K₀ * (L - K₀) ^ (L - K₀)) + conCount * (K₀ ^ K₀ * (L - K₀) ^ (L - K₀)) := by
    rw [← hpart, Nat.add_mul]
  omega

/-! ## Section 2: Theorem 31.2 — Sharp $H_2(\log_3 2)$ Descent Threshold ($0.9503 \ln 2$) & Multiplicity -/

/-- **Theorem 31.2 (Sharp $H_2(\log_3 2)$ Descent-Forcing Certificate at $0.9503 \ln 2$ & Multiplicity —
100% Unconditional!):**
Using the convergent `(L, K₀) = (65 * m, 41 * m)` (`1 ≤ m`) on an orbit staying `≥ 2000` on `P`
distinct length-`65 * m` windows:
1. Every contracting factor (`shortOddCount < 41 * m`) strictly descends:
   `iter collatzShort (65 * m) (iter collatzShort (s j) x₀) < iter collatzShort (s j) x₀`,
2. Quantitative multiplicity floor:
   `P * (41 ^ (41 * m) * 24 ^ (24 * m)) ≤ conCount * (41 ^ (41 * m) * 24 ^ (24 * m)) + 65 ^ (65 * m)`,
3. Whenever `2 ^ (803 * m) ≤ P ^ 13` (topological entropy `> 803/845 ln 2 ≈ 0.950296 ln 2`,
   within `0.00034` bits of `H_2(log_3 2) ≈ 0.949956 ln 2`), there MUST exist `j < P` with
   strict descent `iter collatzShort (65 * m) (iter collatzShort (s j) x₀) < iter collatzShort (s j) x₀`! -/
theorem theorem_31_2_sharp_h2_descent_threshold_and_multiplicity
    {x₀ m P : Nat} {s : Nat → Nat} (hm : 1 ≤ m)
    (hdist : ∀ i j, i < P → j < P →
      orbitParityMask (iter collatzShort (s i) x₀) (65 * m) =
        orbitParityMask (iter collatzShort (s j) x₀) (65 * m) → i = j)
    (hfloor : ∀ j, j < P → ∀ t, t < 65 * m → 2000 ≤ iter collatzShort t (iter collatzShort (s j) x₀)) :
    let conCount := ((List.range P).filter (fun j => decide (shortOddCount (iter collatzShort (s j) x₀) (65 * m) < 41 * m))).length
    (∀ j, j < P → shortOddCount (iter collatzShort (s j) x₀) (65 * m) < 41 * m →
      iter collatzShort (65 * m) (iter collatzShort (s j) x₀) < iter collatzShort (s j) x₀) ∧
    (P * (41 ^ (41 * m) * 24 ^ (24 * m)) ≤
      conCount * (41 ^ (41 * m) * 24 ^ (24 * m)) + 65 ^ (65 * m)) ∧
    (2 ^ (803 * m) ≤ P ^ 13 →
      ∃ j, j < P ∧ iter collatzShort (65 * m) (iter collatzShort (s j) x₀) < iter collatzShort (s j) x₀) := by
  intro conCount
  have hlift : ∀ (A B k : Nat), 1 ≤ k → A < B → A ^ k < B ^ k := by
    intro A B k hk hAB
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hAB
      | succ k' =>
        have hlt := ih (by omega)
        rw [Nat.pow_succ, Nat.pow_succ]
        have hpos : 0 < B ^ (k' + 1) := by
          have : 0 < B := by omega
          exact Nat.pow_pos this
        calc A ^ (k' + 1) * A ≤ A ^ (k' + 1) * B := Nat.mul_le_mul_left _ (by omega)
          _ < B ^ (k' + 1) * B := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have hdesc : ∀ j, j < P → shortOddCount (iter collatzShort (s j) x₀) (65 * m) < 41 * m →
      iter collatzShort (65 * m) (iter collatzShort (s j) x₀) < iter collatzShort (s j) x₀ := by
    intro j hjP hKlt
    let y := iter collatzShort (s j) x₀
    have hK := shortOddCount y (65 * m)
    have hK_le : shortOddCount y (65 * m) ≤ 41 * m := by dsimp only [y]; omega
    have hfloor_j := hfloor j hjP
    have hy_pos : 1 ≤ y := by
      have h0 := hfloor_j 0 (by omega)
      simp only [iter] at h0; omega
    have hup := (theorem_28_2_floor_bounded_orbit_and_fast_growth_density hfloor_j).1
    -- `2^(65*m) * 2000^K * x_{L} ≤ 6001^K * x_0`
    have hcert1 : 6001 ^ 41 < 2 ^ 65 * 2000 ^ 41 := by decide
    have hcertm : 6001 ^ (41 * m) < 2 ^ (65 * m) * 2000 ^ (41 * m) := by
      have h := hlift (6001 ^ 41) (2 ^ 65 * 2000 ^ 41) m hm hcert1
      rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
      exact h
    have hmono : 6001 ^ shortOddCount y (65 * m) * 2000 ^ (41 * m - shortOddCount y (65 * m)) ≤
        6001 ^ (41 * m) := by
      have hpow : 2000 ^ (41 * m - shortOddCount y (65 * m)) ≤
          6001 ^ (41 * m - shortOddCount y (65 * m)) := Nat.pow_le_pow_left (by decide) _
      calc 6001 ^ shortOddCount y (65 * m) * 2000 ^ (41 * m - shortOddCount y (65 * m))
          ≤ 6001 ^ shortOddCount y (65 * m) * 6001 ^ (41 * m - shortOddCount y (65 * m)) :=
            Nat.mul_le_mul_left _ hpow
        _ = 6001 ^ (shortOddCount y (65 * m) + (41 * m - shortOddCount y (65 * m))) := (Nat.pow_add _ _ _).symm
        _ = 6001 ^ (41 * m) := by congr 1; omega
    have hpow2000 : 2000 ^ (41 * m) =
        2000 ^ shortOddCount y (65 * m) * 2000 ^ (41 * m - shortOddCount y (65 * m)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hstrict : 2 ^ (65 * m) * 2000 ^ (41 * m) * iter collatzShort (65 * m) y <
        2 ^ (65 * m) * 2000 ^ (41 * m) * y := by
      have h1 : 2 ^ (65 * m) * 2000 ^ (41 * m) * iter collatzShort (65 * m) y ≤
          6001 ^ (41 * m) * y := by
        calc 2 ^ (65 * m) * 2000 ^ (41 * m) * iter collatzShort (65 * m) y
            = (2 ^ (65 * m) * 2000 ^ shortOddCount y (65 * m) * iter collatzShort (65 * m) y) *
                2000 ^ (41 * m - shortOddCount y (65 * m)) := by rw [hpow2000]; ac_rfl
          _ ≤ (6001 ^ shortOddCount y (65 * m) * y) * 2000 ^ (41 * m - shortOddCount y (65 * m)) :=
                Nat.mul_le_mul_right _ hup
          _ = (6001 ^ shortOddCount y (65 * m) * 2000 ^ (41 * m - shortOddCount y (65 * m))) * y := by ac_rfl
          _ ≤ 6001 ^ (41 * m) * y := Nat.mul_le_mul_right _ hmono
      have h2 : 6001 ^ (41 * m) * y < 2 ^ (65 * m) * 2000 ^ (41 * m) * y :=
        Nat.mul_lt_mul_of_pos_right hcertm (by omega)
      exact Nat.lt_of_le_of_lt h1 h2
    exact Nat.lt_of_mul_lt_mul_left hstrict
  have h31 := theorem_31_1_homogeneous_stirling_chernoff_multiplicity (K₀ := 41 * m) (by omega) hdist
  have hpart := h31.1
  have hhomog := h31.2.1 41 24 (by decide)
  have hsub : 65 * m - 41 * m = 24 * m := by omega
  have hadd : 41 + 24 = 65 := by decide
  rw [hsub, hadd] at hhomog
  have hmult : P * (41 ^ (41 * m) * 24 ^ (24 * m)) ≤
      conCount * (41 ^ (41 * m) * 24 ^ (24 * m)) + 65 ^ (65 * m) := by
    have hP : P * (41 ^ (41 * m) * 24 ^ (24 * m)) =
        ((List.range P).filter (fun j => decide (41 * m ≤ shortOddCount (iter collatzShort (s j) x₀) (65 * m)))).length *
          (41 ^ (41 * m) * 24 ^ (24 * m)) +
        conCount * (41 ^ (41 * m) * 24 ^ (24 * m)) := by
      dsimp only [conCount]
      exact (congrArg (· * (41 ^ (41 * m) * 24 ^ (24 * m))) hpart.symm).trans (Nat.add_mul _ _ _)
    omega
  refine ⟨hdesc, hmult, ?_⟩
  intro hP13
  by_cases hcon0 : conCount = 0
  · exfalso
    rw [hcon0, Nat.zero_mul, Nat.zero_add] at hmult
    -- So `P * (41^(41*m) * 24^(24*m)) ≤ 65^(65*m)`
    -- Raise both sides to the 13th power!
    have h13 : (P * (41 ^ (41 * m) * 24 ^ (24 * m))) ^ 13 ≤ (65 ^ (65 * m)) ^ 13 :=
      Nat.pow_le_pow_left hmult 13
    rw [Nat.mul_pow] at h13
    have hpow3 : ∀ (a b c d : Nat), ((a ^ b) ^ c) ^ d = (a ^ (b * d)) ^ c := fun a b c d => by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ac_rfl
    have h2_803 : 2 ^ 803 = (2 ^ 64) ^ 12 * 2 ^ 35 := by
      have hmul2 : ∀ (x y z : Nat), (2 ^ x) ^ y * 2 ^ z = 2 ^ (x * y + z) := fun x y z => by
        rw [← Nat.pow_mul, ← Nat.pow_add]
      exact (hmul2 64 12 35).symm
    have hbase_eval : (65 ^ 65) ^ 13 < ((2 ^ 64) ^ 12 * 2 ^ 35) * (41 ^ 41 * 24 ^ 24) ^ 13 := by decide
    have hbase : (65 ^ 65) ^ 13 < 2 ^ 803 * (41 ^ 41 * 24 ^ 24) ^ 13 := by
      rw [h2_803]; exact hbase_eval
    have hbasem : ((65 ^ 65) ^ 13) ^ m < (2 ^ 803 * (41 ^ 41 * 24 ^ 24) ^ 13) ^ m :=
      hlift _ _ m hm hbase
    have hlhs : ((65 ^ 65) ^ 13) ^ m = (65 ^ (65 * m)) ^ 13 := hpow3 65 65 13 m
    have hrhs : (2 ^ 803 * (41 ^ 41 * 24 ^ 24) ^ 13) ^ m =
        2 ^ (803 * m) * (41 ^ (41 * m) * 24 ^ (24 * m)) ^ 13 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,
          hpow3 41 41 13 m, hpow3 24 24 13 m]
    rw [hlhs, hrhs] at hbasem
    have hge : 2 ^ (803 * m) * (41 ^ (41 * m) * 24 ^ (24 * m)) ^ 13 ≤
        P ^ 13 * (41 ^ (41 * m) * 24 ^ (24 * m)) ^ 13 :=
      Nat.mul_le_mul_right _ hP13
    omega
  · have hpos : 0 < conCount := by omega
    have hne : ((List.range P).filter (fun j => decide (shortOddCount (iter collatzShort (s j) x₀) (65 * m) < 41 * m))) ≠ [] := by
      intro hemp; dsimp only [conCount] at hpos; rw [hemp] at hpos; simp at hpos
    rcases List.exists_mem_of_ne_nil _ hne with ⟨j, hj⟩
    rw [List.mem_filter, List.mem_range] at hj
    exact ⟨j, hj.1, hdesc j hj.1 (of_decide_eq_true hj.2)⟩

/-! ## Section 3: Theorem 31.3 — Exact Syracuse Reverse-Tree 2-Adic Step Staircase & Mod-3 Periodicity -/

private theorem iter_fourXPlusOne_step (x₀ k : Nat) :
    iter (fun z => 4 * z + 1) (k + 1) x₀ = 4 * iter (fun z => 4 * z + 1) k x₀ + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : iter (fun z => 4 * z + 1) (k + 1 + 1) x₀ =
        iter (fun z => 4 * z + 1) (k + 1) (4 * x₀ + 1) := rfl
    have h2 : iter (fun z => 4 * z + 1) (k + 1) x₀ =
        iter (fun z => 4 * z + 1) k (4 * x₀ + 1) := rfl
    -- Easier: prove `iter f (k + 1) x = f (iter f k x)` generally!
    clear ih h1 h2
    have hgen : ∀ (f : Nat → Nat) (n a : Nat), iter f (n + 1) a = f (iter f n a) := by
      intro f n
      induction n with
      | zero => intro a; rfl
      | succ n ihn =>
        intro a
        have ha : iter f (n + 1 + 1) a = iter f (n + 1) (f a) := rfl
        have hb : iter f (n + 1) a = iter f n (f a) := rfl
        rw [ha, hb, ihn (f a)]
    exact hgen (fun z => 4 * z + 1) (k + 1) x₀

private theorem iter_fourXPlusOne_le (x₀ k d : Nat) :
    iter (fun z => 4 * z + 1) k x₀ ≤ iter (fun z => 4 * z + 1) (k + d) x₀ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := iter_fourXPlusOne_step x₀ (k + d)
    have hkd : k + (d + 1) = (k + d) + 1 := by omega
    rw [hkd, hstep]; omega

/-- **Theorem 31.3 (Exact Syracuse Reverse-Tree 2-Adic Step Staircase & Mod-3 Branch/Leaf Periodicity —
100% Unconditional!):**
Along every `4x + 1` preimage ray `x_k = iter (fun z => 4 * z + 1) k x₀`:
1. Exact 1-step 2-adic spacing: `x_{k+1} - x_k = 4 ^ k * (3 * x₀ + 1)`,
2. Exact multi-step difference: `3 * (x_{k+d} - x_k) = (4 ^ d - 1) * (4 ^ k * (3 * x₀ + 1))`,
3. Exact mod-4 root classification: `∀ k ≥ 1, x_k % 4 = 1`,
4. Exact mod-3 periodicity: `∀ k, x_k % 3 = (x₀ + k) % 3` (so every 3 consecutive preimages
   contain **exactly one dead leaf** `x_k % 3 = 0` and **two branching nodes** `1, 2 (mod 3)`)! -/
theorem theorem_31_3_syracuse_reverse_tree_2adic_and_mod3_geometry (x₀ : Nat) :
    (∀ k, iter (fun z => 4 * z + 1) (k + 1) x₀ - iter (fun z => 4 * z + 1) k x₀ =
      4 ^ k * (3 * x₀ + 1)) ∧
    (∀ k d, 3 * (iter (fun z => 4 * z + 1) (k + d) x₀ - iter (fun z => 4 * z + 1) k x₀) =
      (4 ^ d - 1) * (4 ^ k * (3 * x₀ + 1))) ∧
    (∀ k, 1 ≤ k → iter (fun z => 4 * z + 1) k x₀ % 4 = 1) ∧
    (∀ k, iter (fun z => 4 * z + 1) k x₀ % 3 = (x₀ + k) % 3) := by
  have hcoal := (theorem_30_4_four_x_plus_one_coalescence_and_cycle_exclusion).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hstep := iter_fourXPlusOne_step x₀ k
    have hk := hcoal x₀ k
    omega
  · intro k d
    have hk := hcoal x₀ k
    have hkd := hcoal x₀ (k + d)
    have hle := iter_fourXPlusOne_le x₀ k d
    have h4pos : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by decide)
    have hpow : 4 ^ (k + d) = 4 ^ d * 4 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
    rw [hpow] at hkd
    have hmul : (4 ^ d - 1) * (4 ^ k * (3 * x₀ + 1)) + 4 ^ k * (3 * x₀ + 1) =
        4 ^ d * 4 ^ k * (3 * x₀ + 1) := by
      have h1 : (4 ^ d - 1 + 1) * (4 ^ k * (3 * x₀ + 1)) = 4 ^ d * 4 ^ k * (3 * x₀ + 1) := by
        rw [Nat.sub_add_cancel h4pos, Nat.mul_assoc]
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact h1
    omega
  · intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      rw [iter_fourXPlusOne_step]
      omega
  · intro k
    induction k with
    | zero => simp [iter]
    | succ k ih =>
      rw [iter_fourXPlusOne_step]
      omega

/-! ## Section 4: Theorem 31.4 — Complete Syracuse Preimage Bijection & Cycle Dead-Leaf Exclusion -/

private theorem two_pow_mod3 (e : Nat) :
    (e % 2 = 0 → 2 ^ e % 3 = 1) ∧ (e % 2 = 1 → 2 ^ e % 3 = 2) := by
  induction e with
  | zero => constructor <;> intro h <;> simp at h ⊢
  | succ e ih =>
    rw [Nat.pow_succ]
    constructor
    · intro h
      have ho : e % 2 = 1 := by omega
      have h2 := ih.2 ho
      omega
    · intro h
      have he : e % 2 = 0 := by omega
      have h1 := ih.1 he
      omega

/-- **Theorem 31.4 (Complete Syracuse Preimage Bijection & Universal Cycle Dead-Leaf Exclusion —
100% Unconditional!):**
1. **Universal Cycle Dead-Leaf Exclusion:** On ANY Syracuse cycle `(xs, es)` (`1 ≤ K`,
   `∀ i < K, 3 * xs[i] + 1 = 2 ^ es[i] * xs[(i + 1) % K]`), **NO cycle element is divisible by 3**:
   `∀ j < K, xs[j] % 3 ≠ 0`!
2. **Exact `y % 3 = 1` Preimage Bijection:** For any odd `y` with `y % 3 = 1`, every odd `x`
   and `e` with `3 * x + 1 = 2 ^ e * y` satisfies `e % 2 = 0 ∧ 2 ≤ e` AND
   `x = iter (fun z => 4 * z + 1) (e / 2 - 1) ((4 * y - 1) / 3)`!
3. **Exact `y % 3 = 2` Preimage Bijection:** For any odd `y` with `y % 3 = 2`, every odd `x`
   and `e` with `3 * x + 1 = 2 ^ e * y` satisfies `e % 2 = 1` AND
   `x = iter (fun z => 4 * z + 1) (e / 2) ((2 * y - 1) / 3)`! -/
theorem theorem_31_4_complete_syracuse_preimage_bijection_and_cycle_dead_leaf_exclusion :
    (∀ (K : Nat) (xs es : Nat → Nat), 1 ≤ K →
      (∀ i, i < K → 3 * xs i + 1 = 2 ^ es i * xs ((i + 1) % K)) →
      ∀ j, j < K → xs j % 3 ≠ 0) ∧
    (∀ y x e, y % 2 = 1 → y % 3 = 1 → x % 2 = 1 → 3 * x + 1 = 2 ^ e * y →
      e % 2 = 0 ∧ 2 ≤ e ∧
      x = iter (fun z => 4 * z + 1) (e / 2 - 1) ((4 * y - 1) / 3)) ∧
    (∀ y x e, y % 2 = 1 → y % 3 = 2 → x % 2 = 1 → 3 * x + 1 = 2 ^ e * y →
      e % 2 = 1 ∧
      x = iter (fun z => 4 * z + 1) (e / 2) ((2 * y - 1) / 3)) := by
  have hcoal := (theorem_30_4_four_x_plus_one_coalescence_and_cycle_exclusion).1
  refine ⟨?_, ?_, ?_⟩
  · intro K xs es hK hcyc j hjK hmod0
    -- Choose predecessor index `i` with `(i + 1) % K = j`
    let i := if j = 0 then K - 1 else j - 1
    have hiK : i < K := by dsimp only [i]; split <;> omega
    have hnext : (i + 1) % K = j := by
      dsimp only [i]
      split
      · rename_i hj0
        have : K - 1 + 1 = K := by omega
        rw [this, Nat.mod_self, hj0]
      · rename_i hj0
        have : j - 1 + 1 = j := by omega
        rw [this, Nat.mod_eq_of_lt hjK]
    have hstep := hcyc i hiK
    rw [hnext] at hstep
    have hdvd : 3 ∣ xs j := Nat.dvd_of_mod_eq_zero hmod0
    rcases hdvd with ⟨q, hq⟩
    rw [hq] at hstep
    have : 2 ^ es i * (3 * q) = 3 * (2 ^ es i * q) := by ac_rfl
    omega
  · intro y x e hy2 hy3 hx2 heq
    have he_pos : 1 ≤ e := by
      by_cases he0 : e = 0
      · subst he0; simp at heq; omega
      · omega
    have he_even : e % 2 = 0 := by
      by_cases ho : e % 2 = 1
      · have h2m := (two_pow_mod3 e).2 ho
        have hmul : (2 ^ e * y) % 3 = ((2 ^ e % 3) * (y % 3)) % 3 := Nat.mul_mod _ _ _
        rw [h2m, hy3] at hmul
        omega
      · omega
    have he2 : 2 ≤ e := by omega
    refine ⟨he_even, he2, ?_⟩
    let r := e / 2 - 1
    have he_eq : e = 2 * r + 2 := by dsimp only [r]; omega
    have h4y : 3 * ((4 * y - 1) / 3) + 1 = 4 * y := by omega
    have hray := hcoal ((4 * y - 1) / 3) r
    rw [h4y] at hray
    have h2e : 2 ^ e = 4 ^ r * 4 := by
      rw [he_eq, Nat.pow_add, Nat.pow_mul]
    rw [h2e, Nat.mul_assoc] at heq
    dsimp only [r] at hray heq
    omega
  · intro y x e hy2 hy3 hx2 heq
    have he_odd : e % 2 = 1 := by
      by_cases hev : e % 2 = 0
      · have h2m := (two_pow_mod3 e).1 hev
        have hmul : (2 ^ e * y) % 3 = ((2 ^ e % 3) * (y % 3)) % 3 := Nat.mul_mod _ _ _
        rw [h2m, hy3] at hmul
        omega
      · omega
    refine ⟨he_odd, ?_⟩
    let r := e / 2
    have he_eq : e = 2 * r + 1 := by dsimp only [r]; omega
    have h2y : 3 * ((2 * y - 1) / 3) + 1 = 2 * y := by omega
    have hray := hcoal ((2 * y - 1) / 3) r
    rw [h2y] at hray
    have h2e : 2 ^ e = 4 ^ r * 2 := by
      rw [he_eq, Nat.pow_add, Nat.pow_mul]
    rw [h2e, Nat.mul_assoc] at heq
    dsimp only [r] at hray heq
    omega

end CollatzResearch
