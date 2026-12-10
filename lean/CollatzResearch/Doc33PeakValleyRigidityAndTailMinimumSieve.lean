import CollatzResearch.Doc32AffineDriftContractionDensityAndPeakLaw

/-!
# Monograph 33: Peak–Valley Ascent-Chain Rigidity, Topological Cycle Extrema Conservation, Multi-Scale Divergent Tail-Minimum $2$-Adic Traps & Exact Mod-32 / Mod-96 Sieves

Every theorem in this module is **100% unconditional** in pure zero-Mathlib Lean 4
(ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO LMN, ZERO Barina).

Directly attacking both halves of the remaining Collatz frontier (intermediate-entropy
divergent orbits and arbitrary-$m$ cycles with $m > 93$):

## Main Results

1. **Theorem 33.1 (Peak–Valley Ascent-Chain Exact $2$-Adic & $3$-Adic Rigidity):**
   - `theorem_33_1_peak_valley_ascent_chain_rigidity`:
     Along ANY ascent chain of `r ≥ 1` consecutive upward odd Syracuse steps (`v_{i+1} = (3 * v_i + 1) / 2`)
     ending at a peak `v_r` (`v_r % 4 = 1`):
     1. Exact ascent identity: `2 ^ r * (v_r + 1) = 3 ^ r * (v_0 + 1)`,
     2. Exact $2$-adic valuation of the valley: `2 ^ (r + 1) ∣ (v_0 + 1) ∧ ¬ (2 ^ (r + 2) ∣ (v_0 + 1))`,
     3. Exact $3$-adic divisibility of the peak: `3 ^ r ∣ (v_r + 1)`,
     4. Dual altitude floors: `2 ^ (r + 1) - 1 ≤ v_0` AND `2 * 3 ^ r - 1 ≤ v_r`!

2. **Theorem 33.2 (Universal Cycle Global-Extrema Mod-12 Laws & Exact Peak–Valley Conservation):**
   - `theorem_33_2_cycle_global_extrema_mod12_and_peak_valley_parity`:
     1. On ANY injective non-trivial odd Syracuse cycle (`2 ≤ K`, `xs i > 1`),
        - its global maximum satisfies **`x_max % 12 = 5`**,
        - its global minimum satisfies **`x_min % 12 = 7 ∨ x_min % 12 = 11`**,
     2. **Exact Topological Peak–Valley Conservation:** For ANY cyclic boolean sequence `b : Nat → Bool`
        of period `K ≥ 1`, the number of `true → false` transitions (**peaks**) **EXACTLY EQUALS**
        the number of `false → true` transitions (**valleys**)!

3. **Theorem 33.3 (Infinitely Many Divergent Tail-Minima & Multi-Scale $2$-Adic Cylinder Trap):**
   - `theorem_33_3_divergent_infinitely_many_tail_minima_2adic_trap`:
     For EVERY divergent `collatzShort` orbit (`∀ B, ∃ N, ∀ n ≥ N, B ≤ iter collatzShort n x₀`):
     1. There exist **infinitely many** tail-minimum times (`∀ N₀, ∃ n_* ≥ N₀, ∀ n ≥ N₀, iter collatzShort n_* x₀ ≤ iter collatzShort n x₀`),
     2. At EVERY tail-minimum `y = iter collatzShort n_* x₀`, for EVERY scale `m ≥ 1` with
        `2 ^ (65 * m) * 3 ^ (41 * m) < (2 ^ (65 * m) - 3 ^ (41 * m)) * y`,
        `y` MUST be trapped inside the exponentially thin (`< 2 ^ (-(42/845) * 65 * m)`) bad $2$-adic
        cylinder set: **`41 * m ≤ shortOddCount y (65 * m)`**!

4. **Theorem 33.4 (Exact Mod-32 & Mod-96 Sieve for Divergent Tail-Minima & Cycle Global Minima):**
   - `theorem_33_4_tail_minimum_and_cycle_min_mod32_mod96_sieve`:
     1. For EVERY `y > 1` with `∀ d, y ≤ iter collatzShort d y` (every tail-minimum of any divergent
        orbit AND every global minimum of any non-trivial cycle!):
        **`y % 32 = 7 ∨ y % 32 = 15 ∨ y % 32 = 27 ∨ y % 32 = 31`** (only 4/32 = 12.5% of $\mathbb{N}$!).
     2. Whenever `y` also has an odd Syracuse predecessor (`∃ x e, 3 * x + 1 = 2 ^ e * y`),
        `y % 3 ≠ 0`, collapsing the surviving classes to ONLY **8 of 96 = 8.33%**:
        **`y % 96 ∈ {7, 31, 47, 59, 71, 79, 91, 95}`**!
-/

namespace CollatzResearch

/-! ## Section 1: Theorem 33.1 — Peak–Valley Ascent-Chain Exact $2$-Adic & $3$-Adic Rigidity -/

/-- **Theorem 33.1 (Peak–Valley Ascent-Chain Exact $2$-Adic & $3$-Adic Rigidity — 100% Unconditional!):**
If `v : Nat → Nat` is an ascent chain of `r` consecutive upward odd Syracuse steps
(`∀ i < r, v i % 2 = 1 ∧ 2 * v (i + 1) = 3 * v i + 1`) ending at a peak `v r` with `v r % 4 = 1`:
1. `2 ^ r * (v r + 1) = 3 ^ r * (v 0 + 1)`,
2. `2 ^ (r + 1) ∣ (v 0 + 1) ∧ ¬ (2 ^ (r + 2) ∣ (v 0 + 1))` (exact valuation `v₂(v 0 + 1) = r + 1`!),
3. `3 ^ r ∣ (v r + 1)`,
4. `2 ^ (r + 1) - 1 ≤ v 0 ∧ 2 * 3 ^ r - 1 ≤ v r`! -/
theorem theorem_33_1_peak_valley_ascent_chain_rigidity
    {v : Nat → Nat} {r : Nat}
    (hchain : ∀ i, i < r → v i % 2 = 1 ∧ 2 * v (i + 1) = 3 * v i + 1)
    (hpeak : v r % 4 = 1) :
    (2 ^ r * (v r + 1) = 3 ^ r * (v 0 + 1)) ∧
    (2 ^ (r + 1) ∣ (v 0 + 1) ∧ ¬ (2 ^ (r + 2) ∣ (v 0 + 1))) ∧
    (3 ^ r ∣ (v r + 1)) ∧
    (2 ^ (r + 1) - 1 ≤ v 0 ∧ 2 * 3 ^ r - 1 ≤ v r) := by
  have hid : ∀ k, k ≤ r → 2 ^ k * (v k + 1) = 3 ^ k * (v 0 + 1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 := ih (by omega)
      have hstep := (hchain k (by omega)).2
      have h2v : 2 * (v (k + 1) + 1) = 3 * (v k + 1) := by omega
      calc 2 ^ (k + 1) * (v (k + 1) + 1)
          = 2 ^ k * (2 * (v (k + 1) + 1)) := by rw [Nat.pow_succ]; ac_rfl
        _ = 2 ^ k * (3 * (v k + 1)) := by rw [h2v]
        _ = 3 * (2 ^ k * (v k + 1)) := by ac_rfl
        _ = 3 * (3 ^ k * (v 0 + 1)) := by rw [hk1]
        _ = 3 ^ (k + 1) * (v 0 + 1) := by rw [Nat.pow_succ]; ac_rfl
  have hmain := hid r (Nat.le_refl r)
  have hcop23 : Nat.Coprime (2 ^ (r + 1)) (3 ^ r) :=
    Nat.Coprime.pow_left (r + 1) (Nat.Coprime.pow_right r (by decide : Nat.Coprime 2 3))
  have hcop32 : Nat.Coprime (3 ^ r) (2 ^ r) :=
    Nat.Coprime.pow_left r (Nat.Coprime.pow_right r (by decide : Nat.Coprime 3 2))
  have h2dvd_vr : 2 ∣ (v r + 1) := ⟨(v r + 1) / 2, by omega⟩
  have h2r1_dvd : 2 ^ (r + 1) ∣ (v 0 + 1) := by
    rcases h2dvd_vr with ⟨q, hq⟩
    have hd : 2 ^ (r + 1) ∣ 3 ^ r * (v 0 + 1) := by
      refine ⟨q, ?_⟩
      rw [← hmain, hq, Nat.pow_succ]; ac_rfl
    exact hcop23.dvd_of_dvd_mul_left hd
  have hnot_2r2 : ¬ (2 ^ (r + 2) ∣ (v 0 + 1)) := by
    intro hdiv
    rcases hdiv with ⟨q, hq⟩
    rw [hq] at hmain
    have h4 : 2 ^ r * (v r + 1) = 2 ^ r * (4 * (3 ^ r * q)) := by
      have hpow : 2 ^ (r + 2) = 2 ^ r * 4 := by rw [Nat.pow_add]
      rw [hpow] at hmain
      calc 2 ^ r * (v r + 1) = 3 ^ r * (2 ^ r * 4 * q) := hmain
        _ = 2 ^ r * (4 * (3 ^ r * q)) := by ac_rfl
    have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    have hvr4 : v r + 1 = 4 * (3 ^ r * q) := Nat.eq_of_mul_eq_mul_left hpos h4
    omega
  have h3r_dvd : 3 ^ r ∣ (v r + 1) := by
    have hd : 3 ^ r ∣ 2 ^ r * (v r + 1) := ⟨v 0 + 1, hmain⟩
    exact hcop32.dvd_of_dvd_mul_left hd
  have hfloor0 : 2 ^ (r + 1) - 1 ≤ v 0 := by
    rcases h2r1_dvd with ⟨q, hq⟩
    cases q with
    | zero => simp at hq
    | succ q' =>
      have : 2 ^ (r + 1) ≤ v 0 + 1 := by rw [hq, Nat.mul_succ]; omega
      omega
  have hfloorr : 2 * 3 ^ r - 1 ≤ v r := by
    rcases h3r_dvd with ⟨q, hq⟩
    have hq_even : q % 2 = 0 := by
      have h3odd_all : ∀ n, 3 ^ n % 2 = 1 := by
        intro n
        induction n with
        | zero => simp
        | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
      have h3odd : 3 ^ r % 2 = 1 := h3odd_all r
      have hmul : (3 ^ r * q) % 2 = ((3 ^ r % 2) * (q % 2)) % 2 := Nat.mul_mod _ _ _
      rw [← hq, h3odd] at hmul
      omega
    have hq_pos : 1 ≤ q := by
      cases q with
      | zero => simp at hq
      | succ _ => omega
    have hq2 : 2 ≤ q := by omega
    have hle : 3 ^ r * 2 ≤ 3 ^ r * q := Nat.mul_le_mul_left _ hq2
    omega
  exact ⟨hmain, ⟨h2r1_dvd, hnot_2r2⟩, h3r_dvd, ⟨hfloor0, hfloorr⟩⟩

/-! ## Section 2: Theorem 33.2 — Cycle Global-Extrema Mod-12 & Topological Peak–Valley Conservation -/

private theorem cyclic_transitions_equal (b : Nat → Bool) (K : Nat) (hK : 1 ≤ K) :
    ((List.range K).filter (fun i => b i && !b ((i + 1) % K))).length =
    ((List.range K).filter (fun i => !b i && b ((i + 1) % K))).length := by
  -- Prove the exact telescoping difference on prefixes `0..n-1`:
  -- `(#(true→false) on 0..n-1) + (if b n then 1 else 0) = (#(false→true) on 0..n-1) + (if b 0 then 1 else 0)`!
  have htele : ∀ n,
      ((List.range n).filter (fun i => b i && !b (i + 1))).length + (if b n then 1 else 0) =
      ((List.range n).filter (fun i => !b i && b (i + 1))).length + (if b 0 then 1 else 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.filter_append,
          List.length_append, List.length_append]
      simp only [List.filter_cons, List.filter_nil]
      cases hbn : b n <;> cases hbn1 : b (n + 1) <;> simp [hbn] at ih ⊢ <;> omega
  -- Now compare `((i + 1) % K)` with `i + 1` on `0 .. K - 2`, plus the wrap-around step `K - 1 → 0`!
  have hKm1 : K = (K - 1) + 1 := by omega
  have hsplit : ∀ (p : Nat → Bool),
      ((List.range K).filter p).length =
      ((List.range (K - 1)).filter p).length + (if p (K - 1) then 1 else 0) := by
    intro p
    conv => lhs; rw [hKm1, List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    cases p (K - 1) <;> simp
  have hcongr : ∀ (f g : Nat → Bool) (n : Nat),
      (∀ i, i < n → f i = g i) →
      ((List.range n).filter f).length = ((List.range n).filter g).length := by
    intro f g n hfg
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.filter_append,
          List.length_append, List.length_append, ih (fun i hi => hfg i (by omega))]
      simp only [List.filter_cons, List.filter_nil, hfg n (by omega)]
  have htf_eq : ((List.range (K - 1)).filter (fun i => b i && !b ((i + 1) % K))).length =
      ((List.range (K - 1)).filter (fun i => b i && !b (i + 1))).length := by
    apply hcongr
    intro i hi
    have hlt : i + 1 < K := by omega
    rw [Nat.mod_eq_of_lt hlt]
  have hft_eq : ((List.range (K - 1)).filter (fun i => !b i && b ((i + 1) % K))).length =
      ((List.range (K - 1)).filter (fun i => !b i && b (i + 1))).length := by
    apply hcongr
    intro i hi
    have hlt : i + 1 < K := by omega
    rw [Nat.mod_eq_of_lt hlt]
  have hwrap : (K - 1 + 1) % K = 0 := by
    have : K - 1 + 1 = K := by omega
    rw [this, Nat.mod_self]
  rw [hsplit, hsplit, htf_eq, hft_eq, hwrap]
  have ht := htele (K - 1)
  cases hb0 : b 0 <;> cases hbk : b (K - 1) <;> simp [hb0, hbk] at ht ⊢ <;> omega

/-- **Theorem 33.2 (Universal Cycle Global-Extrema Mod-12 Laws & Exact Peak–Valley Conservation —
100% Unconditional!):**
1. On ANY injective non-trivial odd Syracuse cycle (`2 ≤ K`, `xs i % 2 = 1`, `1 < xs i`,
   `3 * xs i + 1 = 2 ^ es i * xs ((i + 1) % K)`):
   - Any global maximum `xs iMax` (`∀ j < K, xs j ≤ xs iMax`) satisfies **`xs iMax % 12 = 5`**,
   - Any global minimum `xs iMin` (`∀ j < K, xs iMin ≤ xs j`) satisfies **`xs iMin % 12 = 7 ∨ xs iMin % 12 = 11`**,
2. **Exact Topological Peak–Valley Conservation:** For ANY cyclic boolean sequence `b : Nat → Bool`
   of period `K ≥ 1`, the number of `true → false` transitions (**peaks**) **EXACTLY EQUALS**
   the number of `false → true` transitions (**valleys**)! -/
theorem theorem_33_2_cycle_global_extrema_mod12_and_peak_valley_parity :
    (∀ (K : Nat) (xs es : Nat → Nat), 2 ≤ K →
      (∀ i, i < K → xs i % 2 = 1 ∧ 1 < xs i) →
      (∀ i j, i < K → j < K → xs i = xs j → i = j) →
      (∀ i, i < K → 3 * xs i + 1 = 2 ^ es i * xs ((i + 1) % K)) →
      (∀ iMax, iMax < K → (∀ j, j < K → xs j ≤ xs iMax) → xs iMax % 12 = 5) ∧
      (∀ iMin, iMin < K → (∀ j, j < K → xs iMin ≤ xs j) → xs iMin % 12 = 7 ∨ xs iMin % 12 = 11)) ∧
    (∀ (b : Nat → Bool) (K : Nat), 1 ≤ K →
      ((List.range K).filter (fun i => b i && !b ((i + 1) % K))).length =
      ((List.range K).filter (fun i => !b i && b ((i + 1) % K))).length) := by
  have hpv := theorem_32_4_exact_peak_mod12_and_valley_classification
  refine ⟨?_, cyclic_transitions_equal⟩
  intro K xs es hK hodd hinj hcyc
  have hpred : ∀ j, j < K → ∃ p, p < K ∧ (p + 1) % K = j ∧ p ≠ j := by
    intro j hj
    let p := if j = 0 then K - 1 else j - 1
    refine ⟨p, ?_, ?_, ?_⟩
    · dsimp only [p]; split <;> omega
    · dsimp only [p]; split
      · rename_i h0
        have : K - 1 + 1 = K := by omega
        rw [this, Nat.mod_self, h0]
      · rename_i h0
        have : j - 1 + 1 = j := by omega
        rw [this, Nat.mod_eq_of_lt hj]
    · dsimp only [p]; split <;> omega
  have hsucc_ne : ∀ j, j < K → (j + 1) % K < K ∧ (j + 1) % K ≠ j := by
    intro j hj
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    by_cases hlast : j + 1 < K
    · rw [Nat.mod_eq_of_lt hlast]; omega
    · have : j + 1 = K := by omega
      rw [this, Nat.mod_self]; omega
  constructor
  · intro iMax hiMax hmax
    rcases hpred iMax hiMax with ⟨p, hpK, hp_next, hp_ne⟩
    have ⟨hsK, hs_ne⟩ := hsucc_ne iMax hiMax
    have hstep1 := hcyc p hpK
    rw [hp_next] at hstep1
    have hstep2 := hcyc iMax hiMax
    have hlt1 : xs p < xs iMax := by
      have hle := hmax p hpK
      have hne : xs p ≠ xs iMax := fun h => hp_ne (hinj p iMax hpK hiMax h)
      omega
    have hlt2 : xs ((iMax + 1) % K) < xs iMax := by
      have hle := hmax ((iMax + 1) % K) hsK
      have hne : xs ((iMax + 1) % K) ≠ xs iMax := fun h => hs_ne (hinj _ iMax hsK hiMax h)
      omega
    exact (hpv.2.2.1 (xs p) (xs iMax) (xs ((iMax + 1) % K)) (es p) (es iMax)
      (hodd iMax hiMax).2 (hodd p hpK).1 (hodd iMax hiMax).1 (hodd _ hsK).1
      hstep1 hstep2 hlt1 hlt2).1
  · intro iMin hiMin hmin
    rcases hpred iMin hiMin with ⟨p, hpK, hp_next, hp_ne⟩
    have ⟨hsK, hs_ne⟩ := hsucc_ne iMin hiMin
    have hstep1 := hcyc p hpK
    rw [hp_next] at hstep1
    have hstep2 := hcyc iMin hiMin
    have hgt1 : xs iMin < xs p := by
      have hle := hmin p hpK
      have hne : xs p ≠ xs iMin := fun h => hp_ne (hinj p iMin hpK hiMin h)
      omega
    have hgt2 : xs iMin < xs ((iMin + 1) % K) := by
      have hle := hmin ((iMin + 1) % K) hsK
      have hne : xs ((iMin + 1) % K) ≠ xs iMin := fun h => hs_ne (hinj _ iMin hsK hiMin h)
      omega
    exact (hpv.2.2.2 (xs p) (xs iMin) (xs ((iMin + 1) % K)) (es p) (es iMin)
      (hodd iMin hiMin).2 (hodd p hpK).1 (hodd iMin hiMin).1 (hodd _ hsK).1
      hstep1 hstep2 hgt1 hgt2).1

/-! ## Section 3: Theorem 33.3 — Infinitely Many Divergent Tail-Minima & Multi-Scale $2$-Adic Trap -/

private theorem nat_exists_min_of_nonempty (P : Nat → Prop) (h : ∃ v, P v) :
    ∃ v, P v ∧ ∀ w, P w → v ≤ w := by
  rcases h with ⟨v₀, hv₀⟩
  -- Strong induction on `v₀`
  have hstrong : ∀ B, (∃ v, v ≤ B ∧ P v) → ∃ v, P v ∧ ∀ w, P w → v ≤ w := by
    intro B
    induction B with
    | zero =>
      rintro ⟨v, hv0, hPv⟩
      have : v = 0 := by omega
      subst this
      exact ⟨0, hPv, fun w _ => Nat.zero_le w⟩
    | succ B ih =>
      rintro ⟨v, hvB, hPv⟩
      by_cases hlow : ∃ u, u ≤ B ∧ P u
      · exact ih hlow
      · refine ⟨v, hPv, ?_⟩
        intro w hPw
        by_cases hwB : w ≤ B
        · exfalso; exact hlow ⟨w, hwB, hPw⟩
        · omega
  exact hstrong v₀ ⟨v₀, Nat.le_refl v₀, hv₀⟩

private theorem iter_collatzShort_add33 (a b x : Nat) :
    iter collatzShort (a + b) x = iter collatzShort a (iter collatzShort b x) := by
  induction b generalizing x with
  | zero => simp [iter]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    have hstep1 : iter collatzShort ((a + b) + 1) x = iter collatzShort (a + b) (collatzShort x) := rfl
    have hstep2 : iter collatzShort (b + 1) x = iter collatzShort b (collatzShort x) := rfl
    rw [h1, hstep1, hstep2, ih (collatzShort x)]

/-- **Theorem 33.3 (Infinitely Many Divergent Tail-Minima & Multi-Scale $2$-Adic Cylinder Trap —
100% Unconditional!):**
For ANY `collatzShort` orbit (and in particular every divergent orbit):
1. **Infinitely Many Tail-Minima:** For EVERY `N₀ : Nat`, there exists a tail-minimum time `n_* ≥ N₀`
   such that `∀ n ≥ N₀, iter collatzShort n_* x₀ ≤ iter collatzShort n x₀` (and hence
   `∀ d, iter collatzShort n_* x₀ ≤ iter collatzShort d (iter collatzShort n_* x₀)`!).
2. **Multi-Scale $2$-Adic Cylinder Trap:** At EVERY tail-minimum `y` (`∀ d, y ≤ iter collatzShort d y`),
   for EVERY scale `m ≥ 1` with `2 ^ (65 * m) * 3 ^ (41 * m) < (2 ^ (65 * m) - 3 ^ (41 * m)) * y`,
   `y` MUST lie in the exponentially thin (`< 2 ^ (-(42/845) * 65 * m)`) bad $2$-adic cylinder set:
   **`41 * m ≤ shortOddCount y (65 * m)`**! -/
theorem theorem_33_3_divergent_infinitely_many_tail_minima_2adic_trap :
    (∀ x₀ N₀, ∃ nStar, N₀ ≤ nStar ∧
      (∀ n, N₀ ≤ n → iter collatzShort nStar x₀ ≤ iter collatzShort n x₀) ∧
      (∀ d, iter collatzShort nStar x₀ ≤ iter collatzShort d (iter collatzShort nStar x₀))) ∧
    (∀ y m, 1 ≤ m → (∀ d, y ≤ iter collatzShort d y) →
      2 ^ (65 * m) * 3 ^ (41 * m) < (2 ^ (65 * m) - 3 ^ (41 * m)) * y →
      41 * m ≤ shortOddCount y (65 * m)) := by
  refine ⟨?_, ?_⟩
  · intro x₀ N₀
    let P : Nat → Prop := fun v => ∃ n, N₀ ≤ n ∧ iter collatzShort n x₀ = v
    have hne : ∃ v, P v := ⟨iter collatzShort N₀ x₀, N₀, Nat.le_refl N₀, rfl⟩
    rcases nat_exists_min_of_nonempty P hne with ⟨vMin, ⟨nStar, hnStar, hvEq⟩, hmin⟩
    refine ⟨nStar, hnStar, ?_, ?_⟩
    · intro n hn
      rw [hvEq]
      exact hmin (iter collatzShort n x₀) ⟨n, hn, rfl⟩
    · intro d
      rw [← iter_collatzShort_add33 d nStar x₀, hvEq]
      exact hmin (iter collatzShort (d + nStar) x₀) ⟨d + nStar, by omega, rfl⟩
  · intro y m hm htail hthresh
    by_cases hge : 41 * m ≤ shortOddCount y (65 * m)
    · exact hge
    · exfalso
      have hlt : shortOddCount y (65 * m) < 41 * m := by omega
      have hdesc := (theorem_32_2_floor_free_2adic_contraction_density).2.2 m y y hm hlt rfl hthresh
      have hle := htail (65 * m)
      omega

/-! ## Section 4: Theorem 33.4 — Exact Mod-32 & Mod-96 Sieve for Tail-Minima & Cycle Minima -/

/-- **Theorem 33.4 (Exact Mod-32 & Mod-96 Sieve for Divergent Tail-Minima & Cycle Global Minima —
100% Unconditional!):**
1. For EVERY `y > 1` with `∀ d, y ≤ iter collatzShort d y` (every tail-minimum of any divergent orbit
   AND every global minimum of any non-trivial cycle!):
   **`y % 32 = 7 ∨ y % 32 = 15 ∨ y % 32 = 27 ∨ y % 32 = 31`** (only 4/32 = 12.5% of $\mathbb{N}$!).
2. If in addition `y` has an odd Syracuse predecessor (`∃ x e, 3 * x + 1 = 2 ^ e * y`, which holds
   for EVERY cycle global minimum and EVERY non-initial odd tail-minimum!), then `y % 3 ≠ 0`,
   collapsing the surviving residue classes modulo 96 to ONLY **8/96 = 8.33%**:
   **`y % 96 = 7 ∨ y % 96 = 31 ∨ y % 96 = 47 ∨ y % 96 = 59 ∨ y % 96 = 71 ∨ y % 96 = 79 ∨ y % 96 = 91 ∨ y % 96 = 95`**! -/
theorem theorem_33_4_tail_minimum_and_cycle_min_mod32_mod96_sieve :
    (∀ y, 1 < y → (∀ d, y ≤ iter collatzShort d y) →
      y % 32 = 7 ∨ y % 32 = 15 ∨ y % 32 = 27 ∨ y % 32 = 31) ∧
    (∀ y, 1 < y → (∀ d, y ≤ iter collatzShort d y) → (∃ x e, 3 * x + 1 = 2 ^ e * y) →
      y % 96 = 7 ∨ y % 96 = 31 ∨ y % 96 = 47 ∨ y % 96 = 59 ∨
      y % 96 = 71 ∨ y % 96 = 79 ∨ y % 96 = 91 ∨ y % 96 = 95) := by
  have hmod32 : ∀ y, 1 < y → (∀ d, y ≤ iter collatzShort d y) →
      y % 32 = 7 ∨ y % 32 = 15 ∨ y % 32 = 27 ∨ y % 32 = 31 := by
    intro y hy1 htail
    have h1 := htail 1
    have h2 := htail 2
    have h4 := htail 4
    have h5 := htail 5
    have hy_odd : y % 2 = 1 := by
      by_cases he : y % 2 = 0
      · simp only [iter, collatzShort, he, ite_true] at h1; omega
      · omega
    have hy_mod4 : y % 4 = 3 := by
      by_cases h41 : y % 4 = 1
      · have hstep1 : collatzShort y = (3 * y + 1) / 2 := by
          unfold collatzShort
          have hne : ¬ (y % 2 = 0) := by omega
          simp [hne]
        have hstep2 : collatzShort ((3 * y + 1) / 2) = (3 * y + 1) / 4 := by
          unfold collatzShort
          have hev : ((3 * y + 1) / 2) % 2 = 0 := by omega
          simp [hev]
          omega
        have hit2 : iter collatzShort 2 y = (3 * y + 1) / 4 := by
          simp only [iter, hstep1, hstep2]
        rw [hit2] at h2; omega
      · omega
    have hy_ne3_16 : y % 16 ≠ 3 := by
      intro h3
      let q := y / 16
      have hyq : y = 16 * q + 3 := by dsimp only [q]; omega
      have s1 : collatzShort (16 * q + 3) = 24 * q + 5 := by
        unfold collatzShort; have : ¬ ((16 * q + 3) % 2 = 0) := by omega
        simp [this]; omega
      have s2 : collatzShort (24 * q + 5) = 36 * q + 8 := by
        unfold collatzShort; have : ¬ ((24 * q + 5) % 2 = 0) := by omega
        simp [this]; omega
      have s3 : collatzShort (36 * q + 8) = 18 * q + 4 := by
        unfold collatzShort; have : (36 * q + 8) % 2 = 0 := by omega
        simp [this]; omega
      have s4 : collatzShort (18 * q + 4) = 9 * q + 2 := by
        unfold collatzShort; have : (18 * q + 4) % 2 = 0 := by omega
        simp [this]; omega
      have hit4 : iter collatzShort 4 y = 9 * q + 2 := by
        rw [hyq]; simp only [iter, s1, s2, s3, s4]
      rw [hit4, hyq] at h4; omega
    have hy_ne11_32 : y % 32 ≠ 11 := by
      intro h11
      let q := y / 32
      have hyq : y = 32 * q + 11 := by dsimp only [q]; omega
      have s1 : collatzShort (32 * q + 11) = 48 * q + 17 := by
        unfold collatzShort; have : ¬ ((32 * q + 11) % 2 = 0) := by omega
        simp [this]; omega
      have s2 : collatzShort (48 * q + 17) = 72 * q + 26 := by
        unfold collatzShort; have : ¬ ((48 * q + 17) % 2 = 0) := by omega
        simp [this]; omega
      have s3 : collatzShort (72 * q + 26) = 36 * q + 13 := by
        unfold collatzShort; have : (72 * q + 26) % 2 = 0 := by omega
        simp [this]; omega
      have s4 : collatzShort (36 * q + 13) = 54 * q + 20 := by
        unfold collatzShort; have : ¬ ((36 * q + 13) % 2 = 0) := by omega
        simp [this]; omega
      have s5 : collatzShort (54 * q + 20) = 27 * q + 10 := by
        unfold collatzShort; have : (54 * q + 20) % 2 = 0 := by omega
        simp [this]; omega
      have hit5 : iter collatzShort 5 y = 27 * q + 10 := by
        rw [hyq]; simp only [iter, s1, s2, s3, s4, s5]
      rw [hit5, hyq] at h5; omega
    have hy_ne23_32 : y % 32 ≠ 23 := by
      intro h23
      let q := y / 32
      have hyq : y = 32 * q + 23 := by dsimp only [q]; omega
      have s1 : collatzShort (32 * q + 23) = 48 * q + 35 := by
        unfold collatzShort; have : ¬ ((32 * q + 23) % 2 = 0) := by omega
        simp [this]; omega
      have s2 : collatzShort (48 * q + 35) = 72 * q + 53 := by
        unfold collatzShort; have : ¬ ((48 * q + 35) % 2 = 0) := by omega
        simp [this]; omega
      have s3 : collatzShort (72 * q + 53) = 108 * q + 80 := by
        unfold collatzShort; have : ¬ ((72 * q + 53) % 2 = 0) := by omega
        simp [this]; omega
      have s4 : collatzShort (108 * q + 80) = 54 * q + 40 := by
        unfold collatzShort; have : (108 * q + 80) % 2 = 0 := by omega
        simp [this]; omega
      have s5 : collatzShort (54 * q + 40) = 27 * q + 20 := by
        unfold collatzShort; have : (54 * q + 40) % 2 = 0 := by omega
        simp [this]; omega
      have hit5 : iter collatzShort 5 y = 27 * q + 20 := by
        rw [hyq]; simp only [iter, s1, s2, s3, s4, s5]
      rw [hit5, hyq] at h5; omega
    omega
  refine ⟨hmod32, ?_⟩
  intro y hy1 htail ⟨x, e, hpred⟩
  have hm32 := hmod32 y hy1 htail
  have hne3 : y % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ y := Nat.dvd_of_mod_eq_zero h0
    rcases hd with ⟨q, hq⟩
    rw [hq] at hpred
    have : 2 ^ e * (3 * q) = 3 * (2 ^ e * q) := by ac_rfl
    omega
  omega

end CollatzResearch
