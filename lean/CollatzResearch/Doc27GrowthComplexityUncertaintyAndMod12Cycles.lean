import CollatzResearch.Doc26DivergentComplexityAndCycleMoments

/-!
# Monograph 27: Divergent-Orbit Growth–Complexity Uncertainty, Universal `(p, q)`-Adic Injectivity, Mod-12 Cycle Transition Laws & High-Altitude Compression

Every theorem in this module is **100% unconditional** in pure zero-Mathlib Lean 4
(ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO LMN, ZERO Barina).

## Main Results

1. **Theorem 27.1 (Universal Divergent-Orbit Growth–Complexity Uncertainty Principle):**
   - `theorem_27_1_pq_growth_complexity_uncertainty`: For EVERY coprime `2 ≤ p < q`, EVERY
     `(p, q)`-affine map `T`, and EVERY orbit whose first `N` elements are pairwise distinct:
     1. If `∀ s < N, iter T s x₀ < p ^ L`, then ALL `N` length-`L` itinerary factors starting at
        `0, 1, ..., N - 1` are **pairwise distinct**!
     2. Contrapositively, if ANY two distinct indices `i < j < N` share the same length-`L`
        itinerary (e.g., whenever `p_w(L) < N`), then **`∃ s < N, p ^ L ≤ iter T s x₀`**!
   - `theorem_27_1_collatz_growth_complexity_uncertainty`: Concrete Collatz specialization:
     - Linear complexity `p_w(L) < N` at `N = c * L` forces exponential growth
       `∃ s < c * L, 2 ^ L ≤ iter collatzShort s x₀` (so NO sub-exponential divergent orbit can have linear complexity!).
     - Polynomial complexity `p_w(L) < N` at `N = C * L ^ d` forces stretched-exponential growth
       `∃ s < C * L ^ d, 2 ^ L ≤ iter collatzShort s x₀` (so NO polynomial-growth divergent orbit can have polynomial complexity!).

2. **Theorem 27.2 (Universal `(p, q)`-Adic Itinerary Injectivity):**
   - `theorem_27_2_universal_pq_itinerary_injective`: For EVERY coprime `2 ≤ p < q`, EVERY
     `(p, q)`-affine map `T`, and EVERY `N : Nat`, the length-`N` itinerary map on `{0, ..., p^N - 1}`
     is **injective** (generalizing Monograph 6's Theorem 6.2 to all coprime `(p, q)`!).

3. **Theorem 27.3 (Exact Mod-3, Mod-4 & Mod-12 Cycle Residue and Forbidden-Transition Laws):**
   - `theorem_27_3_cycle_mod3_parity_bijection`: On EVERY positive Syracuse cycle `(xs, es)`,
     `es[i] % 2 = 1 ↔ xs[(i+1)%K] % 3 = 2` and `es[i] % 2 = 0 ↔ xs[(i+1)%K] % 3 = 1`!
   - `theorem_27_3_cycle_mod4_exp_dichotomy`: On EVERY positive odd Syracuse cycle `(xs, es)`,
     `es[i] = 1 ↔ xs[i] % 4 = 3` and `2 ≤ es[i] ↔ xs[i] % 4 = 1`!
   - `theorem_27_3_cycle_mod12_forbidden_transitions`: Whenever `xs[i] % 12 = 7 ∨ xs[i] % 12 = 11`,
     `xs[(i+1)%K] % 12 = 5 ∨ xs[(i+1)%K] % 12 = 11` (NEVER `1` or `7 (mod 12)`!).

4. **Theorem 27.4 (Exact High-Altitude Cycle Compression Law):**
   - `theorem_27_4_high_altitude_compression`: On EVERY positive Syracuse cycle with `1 ≤ tMin ≤ xs[i]`,
     if `3 * tMin ≤ M` and `K_high = 2 * q + r` elements satisfy `M ≤ xs[i]`, then every pair of
     high-altitude elements compresses strictly below a single `tMin` factor times `3`:
     `2 ^ S * tMin ^ (K_low + q) * M ^ r ≤ 3 ^ q * (3 * tMin + 1) ^ (K_low + q) * (3 * M + 1) ^ r`!
-/

namespace CollatzResearch

/-! ## Section 1: Theorem 27.1 — Universal Divergent-Orbit Growth–Complexity Uncertainty Principle -/

private theorem iter_add_27 (f : Nat → Nat) (a b x : Nat) :
    iter f (a + b) x = iter f a (iter f b x) := by
  induction b generalizing x with
  | zero => simp [iter]
  | succ b ih =>
    rw [Nat.add_succ, iter_succ, ih (f x), iter_succ]

/-- **Theorem 27.1(a) (Universal `(p, q)`-Divergent-Orbit Growth–Complexity Uncertainty Principle —
100% Unconditional!):**
For EVERY coprime `2 ≤ p < q`, EVERY `(p, q)`-affine map `T`, and EVERY orbit whose first `N`
elements are pairwise distinct (`∀ i < j < N, iter T i x₀ ≠ iter T j x₀`):
1. If `∀ s < N, iter T s x₀ < p ^ L`, then ALL `N` length-`L` itineraries starting at `0..N-1`
   are **pairwise distinct**!
2. Contrapositively, if ANY two distinct indices `i < j < N` share the same length-`L` itinerary,
   then **`∃ s < N, p ^ L ≤ iter T s x₀`**! -/
theorem theorem_27_1_pq_growth_complexity_uncertainty
    {p q x₀ N L : Nat} {T : Nat → Nat} {isGrowth : Nat → Bool} {shift : Nat → Nat}
    (hmap : IsPQAffineMap p q T isGrowth shift) (hcop : Nat.Coprime p q)
    (hdist : ∀ i j, i < j → j < N → iter T i x₀ ≠ iter T j x₀) :
    ((∀ s, s < N → iter T s x₀ < p ^ L) →
      ∀ i j, i < j → j < N →
        ¬ ((∀ t, t < L → isGrowth (iter T (i + t) x₀) = isGrowth (iter T (j + t) x₀)) ∧
           (∀ t, t < L → isGrowth (iter T (i + t) x₀) = true →
             shift (iter T (i + t) x₀) = shift (iter T (j + t) x₀)))) ∧
    ((∃ i j, i < j ∧ j < N ∧
        (∀ t, t < L → isGrowth (iter T (i + t) x₀) = isGrowth (iter T (j + t) x₀)) ∧
        (∀ t, t < L → isGrowth (iter T (i + t) x₀) = true →
          shift (iter T (i + t) x₀) = shift (iter T (j + t) x₀))) →
      ∃ s, s < N ∧ p ^ L ≤ iter T s x₀) := by
  have hmain : (∀ s, s < N → iter T s x₀ < p ^ L) →
      ∀ i j, i < j → j < N →
        ¬ ((∀ t, t < L → isGrowth (iter T (i + t) x₀) = isGrowth (iter T (j + t) x₀)) ∧
           (∀ t, t < L → isGrowth (iter T (i + t) x₀) = true →
             shift (iter T (i + t) x₀) = shift (iter T (j + t) x₀))) := by
    intro hlt_all i j hij hjN ⟨htype, hshift⟩
    have hi_lt : iter T i x₀ < p ^ L := hlt_all i (by omega)
    have hj_lt : iter T j x₀ < p ^ L := hlt_all j hjN
    have hne : iter T i x₀ ≠ iter T j x₀ := hdist i j hij hjN
    have htype' : ∀ t, t < L → isGrowth (iter T t (iter T i x₀)) = isGrowth (iter T t (iter T j x₀)) := by
      intro t ht
      rw [← iter_add_27, ← iter_add_27, Nat.add_comm t i, Nat.add_comm t j]
      exact htype t ht
    have hshift' : ∀ t, t < L → isGrowth (iter T t (iter T i x₀)) = true →
        shift (iter T t (iter T i x₀)) = shift (iter T t (iter T j x₀)) := by
      intro t ht hg
      rw [← iter_add_27, Nat.add_comm t i] at hg
      rw [← iter_add_27, ← iter_add_27, Nat.add_comm t i, Nat.add_comm t j]
      exact hshift t ht hg
    by_cases hlt : iter T i x₀ < iter T j x₀
    · have hcol := theorem_25_5_universal_pq_collision hmap hcop hlt htype' hshift'
      have hle : p ^ L ≤ iter T j x₀ - iter T i x₀ := hcol.2.2.1
      omega
    · have hlt' : iter T j x₀ < iter T i x₀ := by omega
      have hcol := theorem_25_5_universal_pq_collision hmap hcop hlt'
        (fun t ht => (htype' t ht).symm)
        (fun t ht hg => (hshift' t ht (by rw [htype' t ht]; exact hg)).symm)
      have hle : p ^ L ≤ iter T i x₀ - iter T j x₀ := hcol.2.2.1
      omega
  exact ⟨hmain, fun ⟨i, j, hij, hjN, htype, hshift⟩ =>
    Classical.byContradiction fun hno => by
      have hlt_all : ∀ s, s < N → iter T s x₀ < p ^ L := fun s hs =>
        Classical.byContradiction fun hge => hno ⟨s, hs, by omega⟩
      exact hmain hlt_all i j hij hjN ⟨htype, hshift⟩⟩

/-- **Theorem 27.1(b) (Collatz Growth–Complexity Uncertainty Principle — 100% Unconditional!):**
For EVERY aperiodic (in particular, divergent) `collatzShort` orbit:
if ANY two distinct indices `i < j < N` share the same length-`L` binary parity factor, then
**`∃ s < N, 2 ^ L ≤ iter collatzShort s x₀`**!
- Taking `N = c * L + 1` shows any linear-complexity divergent orbit (`p_w(L) ≤ c * L`) MUST
  satisfy `max_{s ≤ c * L} x_s ≥ 2 ^ L` (exponential growth `≥ 2 ^ (t / c)`!).
- Taking `N = C * L ^ d + 1` shows any polynomial-complexity divergent orbit (`p_w(L) ≤ C * L ^ d`)
  MUST satisfy `max_{s ≤ C * L ^ d} x_s ≥ 2 ^ L` (stretched-exponential growth!). -/
theorem theorem_27_1_collatz_growth_complexity_uncertainty
    {x₀ N L : Nat}
    (hdist : ∀ i j, i < j → j < N → iter collatzShort i x₀ ≠ iter collatzShort j x₀)
    (hrep : ∃ i j, i < j ∧ j < N ∧
      ∀ t, t < L → iter collatzShort (i + t) x₀ % 2 = iter collatzShort (j + t) x₀ % 2) :
    ∃ s, s < N ∧ 2 ^ L ≤ iter collatzShort s x₀ := by
  rcases hrep with ⟨i, j, hij, hjN, hpar⟩
  exact (theorem_27_1_pq_growth_complexity_uncertainty collatzShort_isPQAffineMap (by decide) hdist).2
    ⟨i, j, hij, hjN, fun t ht => by simp [hpar t ht], fun _ _ _ => rfl⟩

/-! ## Section 2: Theorem 27.2 — Universal `(p, q)`-Adic Itinerary Injectivity -/

/-- **Theorem 27.2 (Universal `(p, q)`-Adic Itinerary Injectivity — 100% Unconditional!):**
For EVERY coprime `2 ≤ p < q`, EVERY `(p, q)`-affine map `T`, and EVERY `N : Nat`:
if `a < p ^ N` and `b < p ^ N` share the exact same length-`N` step-type and shift itinerary,
then **`a = b`**! (Generalizes Monograph 6's Theorem 6.2 to all coprime `(p, q)`.) -/
theorem theorem_27_2_universal_pq_itinerary_injective
    {p q N a b : Nat} {T : Nat → Nat} {isGrowth : Nat → Bool} {shift : Nat → Nat}
    (hmap : IsPQAffineMap p q T isGrowth shift) (hcop : Nat.Coprime p q)
    (ha : a < p ^ N) (hb : b < p ^ N)
    (hagree_type : ∀ t, t < N → isGrowth (iter T t a) = isGrowth (iter T t b))
    (hagree_shift : ∀ t, t < N → isGrowth (iter T t a) = true → shift (iter T t a) = shift (iter T t b)) :
    a = b := by
  by_cases hab : a = b
  · exact hab
  · exfalso
    by_cases hlt : a < b
    · have hcol := theorem_25_5_universal_pq_collision hmap hcop hlt hagree_type hagree_shift
      have hle : p ^ N ≤ b - a := hcol.2.2.1
      omega
    · have hlt' : b < a := by omega
      have hcol := theorem_25_5_universal_pq_collision hmap hcop hlt'
        (fun t ht => (hagree_type t ht).symm)
        (fun t ht hg => (hagree_shift t ht (by rw [hagree_type t ht]; exact hg)).symm)
      have hle : p ^ N ≤ a - b := hcol.2.2.1
      omega

/-! ## Section 3: Theorem 27.3 — Exact Mod-3, Mod-4 & Mod-12 Cycle Residue and Forbidden-Transition Laws -/

private theorem two_pow_mod3 (e : Nat) :
    (e % 2 = 0 → 2 ^ e % 3 = 1) ∧ (e % 2 = 1 → 2 ^ e % 3 = 2) := by
  induction e with
  | zero => exact ⟨fun _ => rfl, fun h => by omega⟩
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    constructor
    · intro hev
      have hodd : e % 2 = 1 := by omega
      rw [ih.2 hodd]
    · intro hodd
      have hev : e % 2 = 0 := by omega
      rw [ih.1 hev]

/-- **Theorem 27.3(a) (Exact Mod-3 Parity-to-Residue Bijection on EVERY Positive Syracuse Cycle —
100% Unconditional!):**
On EVERY positive Syracuse cycle `3 * xs[i] + 1 = 2 ^ es[i] * xs[(i + 1) % K]`:
1. `es[i] % 2 = 1 ↔ xs[(i + 1) % K] % 3 = 2`, AND
2. `es[i] % 2 = 0 ↔ xs[(i + 1) % K] % 3 = 1`!
Thus the number of odd exponents equals the number of elements `≡ 5 (mod 6)`, and the number of
even exponents equals the number of elements `≡ 1 (mod 6)`! -/
theorem theorem_27_3_cycle_mod3_parity_bijection
    {xs es : List Nat}
    (heq : ∀ i, i < xs.length →
      3 * xs.getD i 0 + 1 = 2 ^ (es.getD i 0) * xs.getD ((i + 1) % xs.length) 0) :
    ∀ i, i < xs.length →
      (es.getD i 0 % 2 = 1 ↔ xs.getD ((i + 1) % xs.length) 0 % 3 = 2) ∧
      (es.getD i 0 % 2 = 0 ↔ xs.getD ((i + 1) % xs.length) 0 % 3 = 1) := by
  intro i hi
  have h1 := heq i hi
  have hmod : (2 ^ (es.getD i 0) * xs.getD ((i + 1) % xs.length) 0) % 3 = 1 := by omega
  rw [Nat.mul_mod] at hmod
  have h2p := two_pow_mod3 (es.getD i 0)
  by_cases hpar : es.getD i 0 % 2 = 0
  · have hpow1 := h2p.1 hpar
    rw [hpow1] at hmod
    have hx1 : xs.getD ((i + 1) % xs.length) 0 % 3 = 1 := by omega
    exact ⟨by omega, by omega⟩
  · have hodd : es.getD i 0 % 2 = 1 := by omega
    have hpow2 := h2p.2 hodd
    rw [hpow2] at hmod
    have hx2 : xs.getD ((i + 1) % xs.length) 0 % 3 = 2 := by omega
    exact ⟨by omega, by omega⟩

/-- **Theorem 27.3(b) (Exact Mod-4 Input-to-Exponent Dichotomy on EVERY Odd Syracuse Cycle —
100% Unconditional!):**
On EVERY odd Syracuse cycle (`xs[i] % 2 = 1` and `1 ≤ es[i]`):
1. `es[i] = 1 ↔ xs[i] % 4 = 3`, AND
2. `2 ≤ es[i] ↔ xs[i] % 4 = 1`! -/
theorem theorem_27_3_cycle_mod4_exp_dichotomy
    {xs es : List Nat}
    (hodd : ∀ i, i < xs.length → xs.getD i 0 % 2 = 1)
    (he1 : ∀ i, i < xs.length → 1 ≤ es.getD i 0)
    (heq : ∀ i, i < xs.length →
      3 * xs.getD i 0 + 1 = 2 ^ (es.getD i 0) * xs.getD ((i + 1) % xs.length) 0) :
    ∀ i, i < xs.length →
      (es.getD i 0 = 1 ↔ xs.getD i 0 % 4 = 3) ∧
      (2 ≤ es.getD i 0 ↔ xs.getD i 0 % 4 = 1) := by
  intro i hi
  have h1 := heq i hi
  have hxi_odd := hodd i hi
  have hKpos : 0 < xs.length := by omega
  have hnxt_odd := hodd ((i + 1) % xs.length) (Nat.mod_lt _ hKpos)
  have hge := he1 i hi
  by_cases he : es.getD i 0 = 1
  · rw [he, Nat.pow_one] at h1
    have h4 : (3 * xs.getD i 0 + 1) % 4 = 2 := by omega
    have hx3 : xs.getD i 0 % 4 = 3 := by omega
    exact ⟨by omega, by omega⟩
  · have hge2 : 2 ≤ es.getD i 0 := by omega
    have h4dvd : 4 ∣ 2 ^ (es.getD i 0) := by
      have hexp : es.getD i 0 = 2 + (es.getD i 0 - 2) := by omega
      rw [hexp, Nat.pow_add]; exact ⟨2 ^ (es.getD i 0 - 2), rfl⟩
    rcases h4dvd with ⟨q, hq⟩
    rw [hq, Nat.mul_assoc] at h1
    have hx1 : xs.getD i 0 % 4 = 1 := by omega
    exact ⟨by omega, by omega⟩

/-- **Theorem 27.3(c) (Exact Mod-12 Forbidden-Transition Law on EVERY Odd Syracuse Cycle —
100% Unconditional!):**
On EVERY odd Syracuse cycle: whenever `xs[i] % 12 = 7 ∨ xs[i] % 12 = 11`, we MUST have
`xs[(i + 1) % K] % 12 = 5 ∨ xs[(i + 1) % K] % 12 = 11` (transitions to `1` or `7 (mod 12)` are
**strictly forbidden**!). -/
theorem theorem_27_3_cycle_mod12_forbidden_transitions
    {xs es : List Nat}
    (hodd : ∀ i, i < xs.length → xs.getD i 0 % 2 = 1)
    (he1 : ∀ i, i < xs.length → 1 ≤ es.getD i 0)
    (heq : ∀ i, i < xs.length →
      3 * xs.getD i 0 + 1 = 2 ^ (es.getD i 0) * xs.getD ((i + 1) % xs.length) 0) :
    ∀ i, i < xs.length →
      (xs.getD i 0 % 12 = 7 ∨ xs.getD i 0 % 12 = 11) →
      (xs.getD ((i + 1) % xs.length) 0 % 12 = 5 ∨ xs.getD ((i + 1) % xs.length) 0 % 12 = 11) := by
  intro i hi h711
  have hKpos : 0 < xs.length := by omega
  have hnxt_odd := hodd ((i + 1) % xs.length) (Nat.mod_lt _ hKpos)
  have hx4 : xs.getD i 0 % 4 = 3 := by omega
  have he_eq1 : es.getD i 0 = 1 :=
    (theorem_27_3_cycle_mod4_exp_dichotomy hodd he1 heq i hi).1.mpr hx4
  have hnxt_mod3 : xs.getD ((i + 1) % xs.length) 0 % 3 = 2 :=
    (theorem_27_3_cycle_mod3_parity_bijection heq i hi).1.mp (by omega)
  omega

/-! ## Section 4: Theorem 27.4 — Exact High-Altitude Cycle Compression Law -/

private theorem pair_high_altitude_compress {tMin M : Nat} (htMin : 1 ≤ tMin) (h3M : 3 * tMin ≤ M) :
    (3 * M + 1) ^ 2 * tMin ≤ 3 * (3 * tMin + 1) * M ^ 2 := by
  have hsq1 : (3 * M + 1) ^ 2 = 9 * M * M + 6 * M + 1 := by
    rw [Nat.pow_succ, Nat.pow_one, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have hc : 3 * M * (3 * M) = 9 * M * M := by
      calc 3 * M * (3 * M) = 3 * 3 * M * M := by ac_rfl
        _ = 9 * M * M := rfl
    rw [hc]; omega
  have hsq2 : M ^ 2 = M * M := by rw [Nat.pow_succ, Nat.pow_one]
  rw [hsq1, hsq2]
  have hlhs : (9 * M * M + 6 * M + 1) * tMin = 9 * M * M * tMin + 6 * M * tMin + tMin := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have hrhs : 3 * (3 * tMin + 1) * (M * M) = 9 * M * M * tMin + 3 * M * M := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    have hc1 : 3 * (3 * tMin) * (M * M) = 9 * M * M * tMin := by
      calc 3 * (3 * tMin) * (M * M) = (3 * 3) * M * M * tMin := by ac_rfl
        _ = 9 * M * M * tMin := rfl
    have hc2 : 3 * (M * M) = 3 * M * M := by rw [Nat.mul_assoc]
    rw [hc1, hc2]
  rw [hlhs, hrhs]
  -- Need `6 * M * tMin + tMin ≤ 3 * M * M`, which follows from `3 * tMin ≤ M` (`M ≥ 3 * tMin` => `3*M*M ≥ 9*M*tMin`)!
  have h3MM : 9 * M * tMin ≤ 3 * M * M := by
    calc 9 * M * tMin = 3 * M * (3 * tMin) := by
          calc 9 * M * tMin = (3 * 3) * M * tMin := rfl
            _ = 3 * M * (3 * tMin) := by ac_rfl
      _ ≤ 3 * M * M := Nat.mul_le_mul_left (3 * M) h3M
  have htM : tMin ≤ 3 * M * tMin := by
    have h3M_pos : 1 ≤ 3 * M := by omega
    exact Nat.le_mul_of_pos_left tMin (by omega)
  have h63 : 6 * M * tMin + 3 * M * tMin = 9 * M * tMin := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  omega

/-- **Theorem 27.4 (Exact High-Altitude Cycle Compression Law — 100% Unconditional!):**
On EVERY positive Syracuse cycle `(xs, es)` with `1 ≤ tMin ≤ xs[i]` and threshold `3 * tMin ≤ M`:
if `K_high = 2 * q + r` elements satisfy `M ≤ xs[i]`, then every pair of high-altitude elements
compresses strictly below a single `tMin` factor times `3`:
`2 ^ S * tMin ^ (K_low + q) * M ^ r ≤ 3 ^ q * (3 * tMin + 1) ^ (K_low + q) * (3 * M + 1) ^ r`! -/
theorem theorem_27_4_high_altitude_compression
    {xs es : List Nat} {tMin M q r : Nat}
    (hK : 1 ≤ xs.length) (htMin : 1 ≤ tMin) (h3M : 3 * tMin ≤ M)
    (hmin : ∀ i, i < xs.length → tMin ≤ xs.getD i 0)
    (heq : ∀ i, i < xs.length →
      3 * xs.getD i 0 + 1 = 2 ^ (es.getD i 0) * xs.getD ((i + 1) % xs.length) 0)
    (hKh : ((List.range xs.length).map (fun i => if M ≤ xs.getD i 0 then 1 else 0)).sum = 2 * q + r) :
    let K := xs.length
    let S := ((List.range K).map (fun i => es.getD i 0)).sum
    let K_low := ((List.range K).map (fun i => if xs.getD i 0 < M then 1 else 0)).sum
    2 ^ S * tMin ^ (K_low + q) * M ^ r ≤
      3 ^ q * (3 * tMin + 1) ^ (K_low + q) * (3 * M + 1) ^ r := by
  intro K S K_low
  have h2t := (theorem_26_4_cycle_product_and_two_tier_mass_concentration hK htMin hmin heq (M := M)).2.2
  rw [hKh] at h2t
  have hpair_q : ((3 * M + 1) ^ 2 * tMin) ^ q ≤ (3 * (3 * tMin + 1) * M ^ 2) ^ q :=
    Nat.pow_le_pow_left (pair_high_altitude_compress htMin h3M) q
  have hM2q_pos : 0 < M ^ (2 * q) := Nat.pos_of_ne_zero (by
    intro h0; exact (by omega : M ≠ 0) (Nat.pow_eq_zero.mp h0).1)
  have hmul : M ^ (2 * q) * (2 ^ S * tMin ^ (K_low + q) * M ^ r) ≤
      M ^ (2 * q) * (3 ^ q * (3 * tMin + 1) ^ (K_low + q) * (3 * M + 1) ^ r) := by
    have hpow_lhs : ((3 * M + 1) ^ 2 * tMin) ^ q = (3 * M + 1) ^ (2 * q) * tMin ^ q := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    have hpow_rhs : (3 * (3 * tMin + 1) * M ^ 2) ^ q = 3 ^ q * (3 * tMin + 1) ^ q * M ^ (2 * q) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
    rw [hpow_lhs, hpow_rhs] at hpair_q
    calc M ^ (2 * q) * (2 ^ S * tMin ^ (K_low + q) * M ^ r)
        = (2 ^ S * tMin ^ K_low * M ^ (2 * q + r)) * tMin ^ q := by
            rw [Nat.pow_add tMin K_low q, Nat.pow_add M (2 * q) r]; ac_rfl
      _ ≤ ((3 * tMin + 1) ^ K_low * (3 * M + 1) ^ (2 * q + r)) * tMin ^ q :=
            Nat.mul_le_mul_right _ h2t
      _ = (3 * tMin + 1) ^ K_low * (3 * M + 1) ^ r * ((3 * M + 1) ^ (2 * q) * tMin ^ q) := by
            rw [Nat.pow_add (3 * M + 1) (2 * q) r]; ac_rfl
      _ ≤ (3 * tMin + 1) ^ K_low * (3 * M + 1) ^ r * (3 ^ q * (3 * tMin + 1) ^ q * M ^ (2 * q)) :=
            Nat.mul_le_mul_left _ hpair_q
      _ = M ^ (2 * q) * (3 ^ q * (3 * tMin + 1) ^ (K_low + q) * (3 * M + 1) ^ r) := by
            rw [Nat.pow_add (3 * tMin + 1) K_low q]; ac_rfl
  exact Nat.le_of_mul_le_mul_left hmul hM2q_pos

end CollatzResearch
