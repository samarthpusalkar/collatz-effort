import CollatzResearch.Doc29EntropyContractionAndDeBruijnRigidity

/-!
# Monograph 30: Fast-Growth Entropy Ceiling, Multi-Scale Branching & Complete Syracuse Reverse-Tree ($4x + 1$) Coalescence Laws

Every theorem in this module is **100% unconditional** in pure zero-Mathlib Lean 4
(ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO LMN, ZERO Barina).

Directly attacking the intermediate-entropy gap from Monograph 29 by fusing **Information Theory**,
**Fast-Growth Multiplicative Bounds**, and **Reverse-Tree Graph Theory**:

## Main Results

1. **Theorem 30.1 (Fast-Growth Entropy Ceiling — Collapsing the Intermediate-Entropy Gap!):**
   - `theorem_30_1_fast_growth_entropy_ceiling`:
     If an orbit stays `≥ M` on `P` distinct length-`L` windows AND grows by at least `2 ^ a` on
     every one of those `P` windows (`2 ^ a * x_{s j} ≤ x_{s j + L}`), and
     `(3 * M + 1) ^ (K₀ - 1) < 2 ^ (L + a) * M ^ (K₀ - 1)`, then for EVERY `c ≥ 1`:
     **`c ^ K₀ * P ≤ (1 + c) ^ L`**!
   - `theorem_30_1_concrete_fast_growth_entropy_ceilings`:
     Concrete pure-integer certificates collapsing the allowed topological entropy as growth rate
     `γ = a / L` increases (at `M ≥ 100`):
     - At `γ = 3/10` (`L = 10 * m, a = 3 * m`): `4 ^ (8 * m + 1) * P ≤ 5 ^ (10 * m)` (`h_top ≤ 0.722 ln 2`!),
     - At `γ = 9/20` (`L = 20 * m, a = 9 * m`): `9 ^ (18 * m + 1) * P ≤ 10 ^ (20 * m)` (`h_top ≤ 0.469 ln 2`!).

2. **Theorem 30.2 (Exact Telescoping Complexity–Branching Conservation Law):**
   - `theorem_30_2_telescoping_complexity_branching`:
     For ANY non-decreasing complexity sequence `p : Nat → Nat` (`∀ ℓ, p ℓ ≤ p (ℓ + 1)`):
     1. `∑_{ℓ < L} (p (ℓ + 1) - p ℓ) = p L - p 0`, AND
     2. Whenever `L * M < p L - p 0` (`1 ≤ L`), there MUST exist a branching scale `ℓ < L` with
        **`M < p (ℓ + 1) - p ℓ`** (at least `M + 1` distinct right-special factors at scale `ℓ`)!

3. **Theorem 30.3 (Complete Syracuse Reverse-Tree Classification):**
   - `theorem_30_3_syracuse_reverse_tree_classification`:
     1. `3 ∣ y → ¬ ∃ x e, 3 * x + 1 = 2 ^ e * y` (multiples of 3 are leaves with ZERO odd preimages!).
     2. `y % 3 = 1 → ∀ k ≥ 1, ∃ x, x % 2 = 1 ∧ 3 * x + 1 = 2 ^ (2 * k) * y` (even-exponent preimage chain!).
     3. `y % 3 = 2 → ∀ k, ∃ x, x % 2 = 1 ∧ 3 * x + 1 = 2 ^ (2 * k + 1) * y` (odd-exponent preimage chain!).

4. **Theorem 30.4 (Exact `4x + 1` Preimage-Chain Coalescence & Cycle Non-Coalescence):**
   - `theorem_30_4_four_x_plus_one_coalescence_and_cycle_exclusion`:
     1. For EVERY `x, k : Nat`, iterating `f(x) = 4 * x + 1` `k` times satisfies
        `3 * iter (fun z => 4 * z + 1) k x + 1 = 4 ^ k * (3 * x + 1)`!
     2. On ANY injective Syracuse cycle `(xs, es)` (distinct odd elements `xs[i] ≠ xs[j]` for `i ≠ j`),
        **NO two cycle elements can lie on the same `4x + 1` preimage chain**:
        `∀ i < K, ∀ j < K, ∀ k ≥ 1, xs[j] ≠ iter (fun z => 4 * z + 1) k (xs[i])`!
-/

namespace CollatzResearch

/-! ## Section 1: Theorem 30.1 — Fast-Growth Entropy Ceiling -/

/-- **Theorem 30.1(a) (Universal Fast-Growth Entropy Ceiling — 100% Unconditional!):**
If an orbit exhibits `P` pairwise distinct length-`L` parity factors at starting times `s 0..P-1`,
stays `≥ M` (`1 ≤ M`) on each window, grows by at least `2 ^ a` on each window
(`2 ^ a * x_{s j} ≤ x_{s j + L}`), and `(3 * M + 1) ^ K_max < 2 ^ (L + a) * M ^ K_max`,
then for EVERY `c ≥ 1`:
**`c ^ (K_max + 1) * P ≤ (1 + c) ^ L`**! -/
theorem theorem_30_1_fast_growth_entropy_ceiling
    {x₀ L a M P K_max c : Nat} {s : Nat → Nat}
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hc : 1 ≤ c)
    (hdist : ∀ i j, i < P → j < P →
      orbitParityMask (iter collatzShort (s i) x₀) L =
        orbitParityMask (iter collatzShort (s j) x₀) L → i = j)
    (hfloor : ∀ j, j < P → ∀ t, t < L → M ≤ iter collatzShort t (iter collatzShort (s j) x₀))
    (hgrow : ∀ j, j < P →
      2 ^ a * iter collatzShort (s j) x₀ ≤ iter collatzShort L (iter collatzShort (s j) x₀))
    (hcert : (3 * M + 1) ^ K_max < 2 ^ (L + a) * M ^ K_max) :
    c ^ (K_max + 1) * P ≤ (1 + c) ^ L := by
  by_cases hle : c ^ (K_max + 1) * P ≤ (1 + c) ^ L
  · exact hle
  · exfalso
    have hent : (1 + c) ^ L < c ^ (K_max + 1) * P := by omega
    rcases theorem_29_1_entropy_contraction_duality hc hdist hent with ⟨j, hjP, hKlt⟩
    let y := iter collatzShort (s j) x₀
    have hKle : shortOddCount y L ≤ K_max := by dsimp only [y]; omega
    have hy_pos : 1 ≤ y := by
      have h0 := hfloor j hjP 0 (by omega)
      simp only [iter] at h0; omega
    have hfast := (theorem_28_2_floor_bounded_orbit_and_fast_growth_density (hfloor j hjP)).2 a hy_pos (hgrow j hjP)
    -- Monotonicity: `(3*M+1)^K * M^(K_max - K) ≤ (3*M+1)^K_max`
    have hmono : (3 * M + 1) ^ shortOddCount y L * M ^ (K_max - shortOddCount y L) ≤ (3 * M + 1) ^ K_max := by
      have hpow : M ^ (K_max - shortOddCount y L) ≤ (3 * M + 1) ^ (K_max - shortOddCount y L) :=
        Nat.pow_le_pow_left (by omega) _
      calc (3 * M + 1) ^ shortOddCount y L * M ^ (K_max - shortOddCount y L)
          ≤ (3 * M + 1) ^ shortOddCount y L * (3 * M + 1) ^ (K_max - shortOddCount y L) :=
            Nat.mul_le_mul_left _ hpow
        _ = (3 * M + 1) ^ (shortOddCount y L + (K_max - shortOddCount y L)) := (Nat.pow_add _ _ _).symm
        _ = (3 * M + 1) ^ K_max := by congr 1; omega
    have hpowM : M ^ K_max = M ^ shortOddCount y L * M ^ (K_max - shortOddCount y L) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hcontra : 2 ^ (L + a) * M ^ K_max ≤ (3 * M + 1) ^ K_max := by
      calc 2 ^ (L + a) * M ^ K_max
          = (2 ^ (L + a) * M ^ shortOddCount y L) * M ^ (K_max - shortOddCount y L) := by
              rw [hpowM]; ac_rfl
        _ ≤ (3 * M + 1) ^ shortOddCount y L * M ^ (K_max - shortOddCount y L) :=
              Nat.mul_le_mul_right _ hfast
        _ ≤ (3 * M + 1) ^ K_max := hmono
    omega

/-- **Theorem 30.1(b) (Concrete Fast-Growth Entropy Ceilings at `γ = 3/10` and `γ = 9/20` —
100% Unconditional!):**
1. At `γ = 3/10` (`L = 10 * m`, `a = 3 * m`, `M = 100`, `1 ≤ m`):
   `4 ^ (8 * m + 1) * P ≤ 5 ^ (10 * m)` (topological entropy `≤ 0.722 ln 2`!),
2. At `γ = 9/20` (`L = 20 * m`, `a = 9 * m`, `M = 100`, `1 ≤ m`):
   `9 ^ (18 * m + 1) * P ≤ 10 ^ (20 * m)` (topological entropy `≤ 0.469 ln 2`!)! -/
theorem theorem_30_1_concrete_fast_growth_entropy_ceilings
    {x₀ m P : Nat} {s : Nat → Nat} (hm : 1 ≤ m) :
    ((∀ i j, i < P → j < P →
        orbitParityMask (iter collatzShort (s i) x₀) (10 * m) =
          orbitParityMask (iter collatzShort (s j) x₀) (10 * m) → i = j) →
      (∀ j, j < P → ∀ t, t < 10 * m → 100 ≤ iter collatzShort t (iter collatzShort (s j) x₀)) →
      (∀ j, j < P → 2 ^ (3 * m) * iter collatzShort (s j) x₀ ≤ iter collatzShort (10 * m) (iter collatzShort (s j) x₀)) →
      4 ^ (8 * m + 1) * P ≤ 5 ^ (10 * m)) ∧
    ((∀ i j, i < P → j < P →
        orbitParityMask (iter collatzShort (s i) x₀) (20 * m) =
          orbitParityMask (iter collatzShort (s j) x₀) (20 * m) → i = j) →
      (∀ j, j < P → ∀ t, t < 20 * m → 100 ≤ iter collatzShort t (iter collatzShort (s j) x₀)) →
      (∀ j, j < P → 2 ^ (9 * m) * iter collatzShort (s j) x₀ ≤ iter collatzShort (20 * m) (iter collatzShort (s j) x₀)) →
      9 ^ (18 * m + 1) * P ≤ 10 ^ (20 * m)) := by
  have hlift : ∀ (A B k : Nat), 1 ≤ k → A < B → A ^ k < B ^ k := by
    intro A B k hk hAB
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simpa using hAB
      · rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.mul_lt_mul_of_lt_of_lt (ih (by omega)) hAB
  constructor
  · intro hdist hfloor hgrow
    have hcert1 : (3 * 100 + 1) ^ 8 < 2 ^ 13 * 100 ^ 8 := by decide
    have hcert_m : (3 * 100 + 1) ^ (8 * m) < 2 ^ (10 * m + 3 * m) * 100 ^ (8 * m) := by
      have h1 : ((3 * 100 + 1) ^ 8) ^ m < (2 ^ 13 * 100 ^ 8) ^ m := hlift _ _ m hm hcert1
      rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
      have h13 : 13 * m = 10 * m + 3 * m := by omega
      rw [← h13]; exact h1
    exact theorem_30_1_fast_growth_entropy_ceiling (by omega) (by decide) (by decide : 1 ≤ 4)
      hdist hfloor hgrow hcert_m
  · intro hdist hfloor hgrow
    have hcert2 : (3 * 100 + 1) ^ 18 < 2 ^ 29 * 100 ^ 18 := by decide
    have hcert_m : (3 * 100 + 1) ^ (18 * m) < 2 ^ (20 * m + 9 * m) * 100 ^ (18 * m) := by
      have h1 : ((3 * 100 + 1) ^ 18) ^ m < (2 ^ 29 * 100 ^ 18) ^ m := hlift _ _ m hm hcert2
      rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
      have h29 : 29 * m = 20 * m + 9 * m := by omega
      rw [← h29]; exact h1
    exact theorem_30_1_fast_growth_entropy_ceiling (by omega) (by decide) (by decide : 1 ≤ 9)
      hdist hfloor hgrow hcert_m

/-! ## Section 2: Theorem 30.2 — Exact Telescoping Complexity–Branching Conservation Law -/

/-- **Theorem 30.2 (Exact Telescoping Complexity–Branching Conservation Law — 100% Unconditional!):**
For ANY non-decreasing sequence `p : Nat → Nat` (`∀ ℓ, p ℓ ≤ p (ℓ + 1)`):
1. `∑_{ℓ < L} (p (ℓ + 1) - p ℓ) = p L - p 0`, AND
2. Whenever `L * M < p L - p 0` (`1 ≤ L`), there MUST exist a branching scale `ℓ < L` with
   **`M < p (ℓ + 1) - p ℓ`**! -/
theorem theorem_30_2_telescoping_complexity_branching
    {p : Nat → Nat} (hmono : ∀ ℓ, p ℓ ≤ p (ℓ + 1)) (L : Nat) :
    ((List.range L).map (fun ℓ => p (ℓ + 1) - p ℓ)).sum = p L - p 0 ∧
    (∀ M, L * M < p L - p 0 → ∃ ℓ, ℓ < L ∧ M < p (ℓ + 1) - p ℓ) := by
  have hmono_le : ∀ n, p 0 ≤ p n := by
    intro n; induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.le_trans ih (hmono n)
  have htel : ∀ n, ((List.range n).map (fun ℓ => p (ℓ + 1) - p ℓ)).sum = p n - p 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have h1 := hmono_le n; have h2 := hmono n; omega
  have hL := htel L
  refine ⟨hL, fun M hlt => Classical.byContradiction fun hno => ?_⟩
  have hall : ∀ ℓ, ℓ < L → p (ℓ + 1) - p ℓ ≤ M := fun ℓ hℓ =>
    Classical.byContradiction fun hgt => hno ⟨ℓ, hℓ, by omega⟩
  have hsum_le : ((List.range L).map (fun ℓ => p (ℓ + 1) - p ℓ)).sum ≤ L * M := by
    have haux : ∀ n, n ≤ L → ((List.range n).map (fun ℓ => p (ℓ + 1) - p ℓ)).sum ≤ n * M := by
      intro n hn; induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, Nat.succ_mul]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        have := ih (by omega); have := hall n (by omega); omega
    exact haux L (Nat.le_refl L)
  omega

/-! ## Section 3: Theorem 30.3 — Complete Syracuse Reverse-Tree Classification -/

private theorem pow2_mod3_30 (k : Nat) :
    2 ^ (2 * k) % 3 = 1 ∧ 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have h2 : 2 * (k + 1) + 1 = 2 * (k + 1) + 1 := rfl
    have hev : 2 ^ (2 * (k + 1)) % 3 = 1 := by
      rw [h1, Nat.pow_succ, Nat.mul_mod, ih.2]
    have hodd : 2 ^ (2 * (k + 1) + 1) % 3 = 2 := by
      rw [Nat.pow_succ, Nat.mul_mod, hev]
    exact ⟨hev, hodd⟩

/-- **Theorem 30.3 (Complete Syracuse Reverse-Tree Classification — 100% Unconditional!):**
1. Multiples of 3 (`3 ∣ y`) have **ZERO** preimages (`¬ ∃ x e, 3 * x + 1 = 2 ^ e * y`).
2. Every odd `y ≡ 1 (mod 3)` has an infinite even-exponent odd preimage chain
   (`∀ k ≥ 1, ∃ x, x % 2 = 1 ∧ 3 * x + 1 = 2 ^ (2 * k) * y`).
3. Every odd `y ≡ 2 (mod 3)` has an infinite odd-exponent odd preimage chain
   (`∀ k, ∃ x, x % 2 = 1 ∧ 3 * x + 1 = 2 ^ (2 * k + 1) * y`)! -/
theorem theorem_30_3_syracuse_reverse_tree_classification (y : Nat) :
    (3 ∣ y → ¬ ∃ x e, 3 * x + 1 = 2 ^ e * y) ∧
    (y % 2 = 1 → y % 3 = 1 → ∀ k, 1 ≤ k → ∃ x, x % 2 = 1 ∧ 3 * x + 1 = 2 ^ (2 * k) * y) ∧
    (y % 2 = 1 → y % 3 = 2 → ∀ k, ∃ x, x % 2 = 1 ∧ 3 * x + 1 = 2 ^ (2 * k + 1) * y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨q, hq⟩ ⟨x, e, heq⟩
    rw [hq, ← Nat.mul_assoc, Nat.mul_comm (2 ^ e) 3, Nat.mul_assoc] at heq
    omega
  · intro hy2 hy3 k hk
    have hpow := (pow2_mod3_30 k).1
    have hmod3 : (2 ^ (2 * k) * y) % 3 = 1 := by rw [Nat.mul_mod, hpow, hy3]
    have hpos : 1 ≤ 2 ^ (2 * k) * y := by
      have h1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ 2 (by decide)
      have h2 : 1 ≤ y := by omega
      exact Nat.mul_le_mul h1 h2
    have h2ev : 2 ∣ 2 ^ (2 * k) := by
      have : 2 * k = (2 * k - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact ⟨2 ^ (2 * k - 1), Nat.mul_comm _ _⟩
    rcases h2ev with ⟨m, hm⟩
    let x := (2 ^ (2 * k) * y - 1) / 3
    have h3x : 3 * x + 1 = 2 ^ (2 * k) * y := by dsimp only [x]; omega
    have hxodd : x % 2 = 1 := by
      rw [hm, Nat.mul_assoc] at h3x; omega
    exact ⟨x, hxodd, h3x⟩
  · intro hy2 hy3 k
    have hpow := (pow2_mod3_30 k).2
    have hmod3 : (2 ^ (2 * k + 1) * y) % 3 = 1 := by rw [Nat.mul_mod, hpow, hy3]
    have hpos : 1 ≤ 2 ^ (2 * k + 1) * y := by
      have h1 : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_pow _ 2 (by decide)
      have h2 : 1 ≤ y := by omega
      exact Nat.mul_le_mul h1 h2
    have h2ev : 2 ∣ 2 ^ (2 * k + 1) := by
      rw [Nat.pow_succ]; exact ⟨2 ^ (2 * k), Nat.mul_comm _ _⟩
    rcases h2ev with ⟨m, hm⟩
    let x := (2 ^ (2 * k + 1) * y - 1) / 3
    have h3x : 3 * x + 1 = 2 ^ (2 * k + 1) * y := by dsimp only [x]; omega
    have hxodd : x % 2 = 1 := by
      rw [hm, Nat.mul_assoc] at h3x; omega
    exact ⟨x, hxodd, h3x⟩

/-! ## Section 4: Theorem 30.4 — Exact `4x + 1` Preimage-Chain Coalescence & Cycle Non-Coalescence -/

/-- **Theorem 30.4 (Exact `4x + 1` Preimage-Chain Coalescence & Cycle Non-Coalescence —
100% Unconditional!):**
1. For EVERY `x, k : Nat`, `3 * iter (fun z => 4 * z + 1) k x + 1 = 4 ^ k * (3 * x + 1)`.
2. On ANY injective odd Syracuse cycle `(xs, es)` (`xs[i] = xs[j] → i = j`),
   **NO two cycle elements can lie on the same `4x + 1` preimage chain**:
   `∀ i < K, ∀ j < K, ∀ k ≥ 1, xs[j] ≠ iter (fun z => 4 * z + 1) k (xs[i])`! -/
theorem theorem_30_4_four_x_plus_one_coalescence_and_cycle_exclusion :
    (∀ x k, 3 * iter (fun z => 4 * z + 1) k x + 1 = 4 ^ k * (3 * x + 1)) ∧
    (∀ (xs es : List Nat),
      1 ≤ xs.length →
      (∀ i, i < xs.length → xs.getD i 0 % 2 = 1) →
      (∀ i j, i < xs.length → j < xs.length → xs.getD i 0 = xs.getD j 0 → i = j) →
      (∀ i, i < xs.length →
        3 * xs.getD i 0 + 1 = 2 ^ (es.getD i 0) * xs.getD ((i + 1) % xs.length) 0) →
      ∀ i j k, i < xs.length → j < xs.length → 1 ≤ k →
        xs.getD j 0 ≠ iter (fun z => 4 * z + 1) k (xs.getD i 0)) := by
  have hchain : ∀ x k, 3 * iter (fun z => 4 * z + 1) k x + 1 = 4 ^ k * (3 * x + 1) := by
    intro x k
    induction k generalizing x with
    | zero => simp [iter]
    | succ k ih =>
      rw [iter_succ, ih (4 * x + 1), Nat.pow_succ]
      have h1 : 3 * (4 * x + 1) + 1 = 4 * (3 * x + 1) := by omega
      rw [h1]; ac_rfl
  refine ⟨hchain, fun xs es hK hodd hinj heq i j k hi hj hk hxj => ?_⟩
  -- `3 * xs[j] + 1 = 4^k * (3 * xs[i] + 1) = 2^(2*k + es[i]) * xs[(i+1)%K]`!
  -- Meanwhile `3 * xs[j] + 1 = 2^(es[j]) * xs[(j+1)%K]`. Since both `xs[(i+1)%K]` and `xs[(j+1)%K]` are odd,
  -- they MUST be equal!
  have heq_i := heq i hi
  have heq_j := heq j hj
  rw [hxj, hchain] at heq_j
  have h4pow : 4 ^ k = 2 ^ (2 * k) := by rw [Nat.pow_mul]
  rw [h4pow, heq_i, ← Nat.mul_assoc, ← Nat.pow_add] at heq_j
  -- Now `2 ^ (2 * k + es[i]) * xs[(i+1)%K] = 2 ^ es[j] * xs[(j+1)%K]` with both odd!
  have hodd_next_i := hodd ((i + 1) % xs.length) (Nat.mod_lt _ (by omega))
  have hodd_next_j := hodd ((j + 1) % xs.length) (Nat.mod_lt _ (by omega))
  have hodd_eq : ∀ a b u v, u % 2 = 1 → v % 2 = 1 → 2 ^ a * u = 2 ^ b * v → u = v := by
    intro a b u v hu hv hmul
    by_cases hab : a = b
    · subst hab
      have h2pos : 0 < 2 ^ a := Nat.pos_of_ne_zero (fun h => (by decide : 2 ≠ 0) (Nat.pow_eq_zero.mp h).1)
      exact Nat.eq_of_mul_eq_mul_left h2pos hmul
    · exfalso
      by_cases hlt : a < b
      · have h2pos : 0 < 2 ^ a := Nat.pos_of_ne_zero (fun h => (by decide : 2 ≠ 0) (Nat.pow_eq_zero.mp h).1)
        have hsplit : b = a + (b - a) := by omega
        rw [hsplit, Nat.pow_add, Nat.mul_assoc] at hmul
        have hcancel := Nat.eq_of_mul_eq_mul_left h2pos hmul
        have h2d : 2 ∣ 2 ^ (b - a) := by
          have : b - a = (b - a - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact ⟨2 ^ (b - a - 1), Nat.mul_comm _ _⟩
        rcases h2d with ⟨q, hq⟩
        rw [hq, Nat.mul_assoc] at hcancel; omega
      · have h2pos : 0 < 2 ^ b := Nat.pos_of_ne_zero (fun h => (by decide : 2 ≠ 0) (Nat.pow_eq_zero.mp h).1)
        have hsplit : a = b + (a - b) := by omega
        rw [hsplit, Nat.pow_add, Nat.mul_assoc] at hmul
        have hcancel := Nat.eq_of_mul_eq_mul_left h2pos hmul
        have h2d : 2 ∣ 2 ^ (a - b) := by
          have : a - b = (a - b - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact ⟨2 ^ (a - b - 1), Nat.mul_comm _ _⟩
        rcases h2d with ⟨q, hq⟩
        rw [hq, Nat.mul_assoc] at hcancel; omega
  have hnext_eq : xs.getD ((i + 1) % xs.length) 0 = xs.getD ((j + 1) % xs.length) 0 :=
    hodd_eq (2 * k + es.getD i 0) (es.getD j 0) _ _ hodd_next_i hodd_next_j heq_j
  have hidx_eq : (i + 1) % xs.length = (j + 1) % xs.length :=
    hinj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hnext_eq
  -- Since `i, j < K`, `(i + 1) % K = (j + 1) % K` forces `i = j`!
  have hij : i = j := by
    by_cases hi1 : i + 1 < xs.length <;> by_cases hj1 : j + 1 < xs.length
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hidx_eq; omega
    · have hjK : j + 1 = xs.length := by omega
      rw [Nat.mod_eq_of_lt hi1, hjK, Nat.mod_self] at hidx_eq; omega
    · have hiK : i + 1 = xs.length := by omega
      rw [hiK, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hidx_eq; omega
    · omega
  subst hij
  -- Now `xs[i] = iter (4*·+1) k (xs[i])`, impossible since `k ≥ 1` implies strictly greater!
  have hgt : ∀ n z, 1 ≤ n → z < iter (fun w => 4 * w + 1) n z := by
    intro n; induction n with
    | zero => intro _ h; omega
    | succ n ih =>
      intro z _
      rw [iter_succ]
      by_cases hn0 : n = 0
      · subst hn0; simp [iter]; omega
      · have := ih (4 * z + 1) (by omega); omega
  have := hgt k (xs.getD i 0) hk
  omega

end CollatzResearch
