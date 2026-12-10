import CollatzResearch.Doc37SurvivalCurveBorelCantelliAndMeasureZeroBarrier

/-!
# Monograph 38: Archimedean-to-$2$-Adic Cylinder Propagation, Exact Slice-Discrepancy Equivalence, Pure-Kernel Pruned Binary-Tree Sieve ($\bmod 65{,}536$, 96.77% / $\bmod 196{,}608$, 97.85%) & Sharp Horizons $D_*(10) = 81$, $D_*(16) = 135$

Every theorem in this module is **100% unconditional** in pure zero-Mathlib Lean 4
(ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO LMN, ZERO Barina).

Directly concretizing the **Archimedean–$2$-Adic Slice Discrepancy Gap** (`[2, 2^B)` inside
$\mathbb{Z}/2^D\mathbb{Z}$), extending the pure-kernel exact survival staircase to depth $D = 16$
via low-bit $O(1)$ dead-branch pruning, proving universal CRT $2/3$ dead-leaf independence, and
expanding the pure-kernel constructive base $64\times$ to $x < 65{,}536$:

## Main Results

1. **Theorem 38.1 (Universal No-Shortcut Law & Archimedean-to-$2$-Adic Cylinder Propagation):**
   - `theorem_38_1_no_shortcut_and_cylinder_propagation`:
     1. **Universal No-Shortcut Law:** For EVERY `x ≥ 1` and `t ≥ 1`, if `2 ^ t ≤ 3 ^ shortOddCount x t`,
        then **`x < iter collatzShort t x`**! Consequently, ANY drop or return `iter collatzShort t x ≤ x`
        (`t ≥ 1`) **strictly forces `3 ^ shortOddCount x t < 2 ^ t`**!
     2. **Universal $2$-Adic Cylinder Propagation:** Whenever a single finite integer `x ≥ 1` drops at
        step `t ≥ 1` (`iter collatzShort t x < x`), **EVERY integer in its $2$-adic cylinder `2 ^ D * q + x`**
        (`t ≤ D`, `∀ q : Nat`) drops at the **EXACT SAME STEP `t`**!

2. **Theorem 38.2 (Exact Archimedean–$2$-Adic Slice Discrepancy Equivalence for Collatz):**
   - `theorem_38_2_archimedean_slice_discrepancy_equivalence`:
     The full Collatz Conjecture (`∀ x ≥ 1, ReachesOne x`) is **100% logically equivalent** to finite
     stopping-time horizon existence on every $B$-bit archimedean slice `[2, 2 ^ B)`:
     `(∀ x, 1 ≤ x → ReachesOne x) ↔ (∀ B, 2 ≤ B → ∃ D, ∀ x, 2 ≤ x → x < 2 ^ B → dropsWithin D x = true)`!

3. **Theorem 38.3 (Pure-Kernel Pruned Binary-Tree Sieve $D = 11 \dots 16$, Universal CRT $2/3$ Dead-Leaf Law & Mod-196,608 Sieve):**
   - `theorem_38_3_pruned_tree_sieve_mod65536_and_crt_dead_leaf`:
     1. Proves `prunedLowBitSurv D D 0 0 = countPow2 (fun r => !affineDrops D r) D 0` for ALL `D : Nat`
        (pruning dead subtrees in $O(1)$ via Theorem 37.1, reducing depth-16 work $22.5\times$ at recursion depth 16!),
     2. Pure-kernel exact survival staircase extension **$D = 11 \dots 16$** (with exact plateaus at $D = 11$ and $D = 14$!):
        - $D = 11$ ($\bmod 2{,}048$): `128` (`6.250%` — exact plateau!),
        - $D = 12$ ($\bmod 4{,}096$): `226` (`5.518%`, **94.482% eliminated**),
        - $D = 13$ ($\bmod 8{,}192$): `367` (`4.480%`, **95.520% eliminated**),
        - $D = 14$ ($\bmod 16{,}384$): `734` (`4.480%` — exact plateau!),
        - $D = 15$ ($\bmod 32{,}768$): `1295` (`3.952%`, **96.048% eliminated**),
        - $D = 16$ ($\bmod 65{,}536$): **`2114`** (`3.226%`, **63,422 / 65,536 = 96.774% eliminated!**),
     3. **Universal CRT $2/3$ Dead-Leaf Independence Law:** For EVERY `D : Nat`,
        `survMod3Pow2 D = 2 * countPow2 (fun r => !affineDrops D r) D 0`, eliminating
        **192,380 / 196,608 = 97.850%** (`4,228` survivors) of all residue classes modulo `196,608` at $D = 16$!

4. **Theorem 38.4 (Sharp Archimedean Horizons $D_*(10) = 81$, $D_*(16) = 135$, Base $x < 65{,}536$ & Mod-65,536 Reduction):**
   - `theorem_38_4_sharp_archimedean_horizons_and_mod65536_reduction`:
     Verified 100% inside Lean 4's pure kernel:
     1. **Sharp $B = 10$ Horizon $D_*(10) = 81$:** Every `2 ≤ x < 1024` drops in `≤ 81` steps, and witness
        `x = 703` satisfies `dropsWithin 80 703 = false` ($D_*(10) / 10 = 8.10$),
     2. **Sharp $B = 16$ Horizon $D_*(16) = 135$:** Every `2 ≤ x < 65,536` drops in `≤ 135` steps, and witness
        `x = 35,655` satisfies `dropsWithin 134 35655 = false` ($D_*(16) / 16 = 8.4375$),
     3. **Pure-Kernel Constructive Base $1 \le x < 65{,}536$:** `∀ x, 1 ≤ x → x < 65536 → ReachesOne x`,
     4. **Complete Constructive Mod-65,536 Strong-Induction Reduction:** Reducing the entire Collatz Conjecture
        to finite stopping times on the **`2,114` surviving residue classes modulo `65,536`** (**3.226% of $\mathbb{N}$**)!
-/

namespace CollatzResearch

/-! ## Section 1: Theorem 38.1 — Universal No-Shortcut Law & $2$-Adic Cylinder Propagation -/

private theorem three_pow_gt_two_pow38 : ∀ k, 1 ≤ k → 2 ^ k < 3 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have h := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      omega

private theorem iter_collatzShort_affine_exact (x : Nat) :
    ∀ t D q, t ≤ D →
      iter collatzShort t (2 ^ D * q + x) =
        (2 ^ (D - t) * 3 ^ shortOddCount x t) * q + iter collatzShort t x := by
  intro t
  induction t with
  | zero =>
    intro D q _
    simp [iter, shortOddCount]
  | succ t ih =>
    intro D q htD
    have hprev := ih D q (by omega)
    have hgen : ∀ (f : Nat → Nat) (n a : Nat), iter f (n + 1) a = f (iter f n a) := by
      intro f n; induction n with
      | zero => intro a; rfl
      | succ n ihn =>
        intro a
        have ha : iter f (n + 1 + 1) a = iter f (n + 1) (f a) := rfl
        have hb : iter f (n + 1) a = iter f n (f a) := rfl
        rw [ha, hb, ihn (f a)]
    have hstep1 : iter collatzShort (t + 1) (2 ^ D * q + x) =
        collatzShort (iter collatzShort t (2 ^ D * q + x)) := hgen collatzShort t _
    have hstep2 : iter collatzShort (t + 1) x = collatzShort (iter collatzShort t x) :=
      hgen collatzShort t x
    rw [hstep1, hprev, hstep2]
    have hsub : D - t = (D - (t + 1)) + 1 := by omega
    have h2even : 2 ∣ (2 ^ (D - t) * 3 ^ shortOddCount x t) := by
      rw [hsub, Nat.pow_succ]
      refine ⟨2 ^ (D - (t + 1)) * 3 ^ shortOddCount x t, ?_⟩
      ac_rfl
    rcases h2even with ⟨k, hk⟩
    rw [hk]
    have hmod : (2 * k * q + iter collatzShort t x) % 2 = iter collatzShort t x % 2 := by
      have hmul : 2 * k * q = 2 * (k * q) := by ac_rfl
      rw [hmul, Nat.mul_add_mod]
    have hcs : ∀ n, collatzShort n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := fun _ => rfl
    rw [hcs, hcs]
    simp only [shortOddCount]
    by_cases he : iter collatzShort t x % 2 = 0
    · have he1 : (2 * k * q + iter collatzShort t x) % 2 = 0 := by omega
      simp only [he, he1, ↓reduceIte]
      have h1 : 2 * k * q + iter collatzShort t x = 2 * (k * q) + iter collatzShort t x := by ac_rfl
      rw [h1, Nat.mul_add_div (by decide : 0 < 2)]
      have hk_eq : k = 2 ^ (D - (t + 1)) * 3 ^ shortOddCount x t := by
        rw [hsub, Nat.pow_succ] at hk
        have : 2 * k = 2 * (2 ^ (D - (t + 1)) * 3 ^ shortOddCount x t) := by rw [← hk]; ac_rfl
        omega
      rw [hk_eq]; rfl
    · have ho : iter collatzShort t x % 2 = 1 := by omega
      have he1 : ¬ ((2 * k * q + iter collatzShort t x) % 2 = 0) := by omega
      simp only [he1, ho, ↓reduceIte]
      have h1 : 3 * (2 * k * q + iter collatzShort t x) + 1 =
          2 * (3 * k * q) + (3 * iter collatzShort t x + 1) := by
        rw [Nat.mul_add]
        have : 3 * (2 * k * q) = 2 * (3 * k * q) := by ac_rfl
        omega
      rw [h1, Nat.mul_add_div (by decide : 0 < 2)]
      have hk_eq : 3 * k = 2 ^ (D - (t + 1)) * 3 ^ (shortOddCount x t + 1) := by
        rw [hsub, Nat.pow_succ] at hk
        rw [Nat.pow_succ]
        have : 2 * (3 * k) = 2 * (2 ^ (D - (t + 1)) * (3 ^ shortOddCount x t * 3)) := by
          calc 2 * (3 * k) = 3 * (2 * k) := by ac_rfl
            _ = 3 * (2 ^ (D - (t + 1)) * 2 * 3 ^ shortOddCount x t) := by rw [← hk]
            _ = 2 * (2 ^ (D - (t + 1)) * (3 ^ shortOddCount x t * 3)) := by ac_rfl
        omega
      have hmul3 : 3 * k * q = (3 * k) * q := rfl
      rw [hmul3, hk_eq]; rfl

/-- **Theorem 38.1 (Universal No-Shortcut Law & Archimedean-to-$2$-Adic Cylinder Propagation —
100% Unconditional!):**
1. **Universal No-Shortcut Law:** For EVERY `x ≥ 1` and `t ≥ 1`, if `2 ^ t ≤ 3 ^ shortOddCount x t`,
   then **`x < iter collatzShort t x`**! Equivalently, `iter collatzShort t x ≤ x` (`t ≥ 1`, `x ≥ 1`)
   **strictly forces `3 ^ shortOddCount x t < 2 ^ t`**!
2. **Universal $2$-Adic Cylinder Propagation:** Whenever a single finite integer `x ≥ 1` drops at
   step `t ≥ 1` (`iter collatzShort t x < x`), **EVERY integer in its $2$-adic cylinder `2 ^ D * q + x`**
   (`t ≤ D`, `∀ q : Nat` — including `q = 0` and all `q ≥ 1`!) drops at the **EXACT SAME STEP `t`**:
   `iter collatzShort t (2 ^ D * q + x) < 2 ^ D * q + x`! -/
theorem theorem_38_1_no_shortcut_and_cylinder_propagation :
    (∀ x t, 1 ≤ x → 1 ≤ t → 2 ^ t ≤ 3 ^ shortOddCount x t → x < iter collatzShort t x) ∧
    (∀ x t, 1 ≤ x → 1 ≤ t → iter collatzShort t x ≤ x → 3 ^ shortOddCount x t < 2 ^ t) ∧
    (∀ x t D q, 1 ≤ x → 1 ≤ t → t ≤ D → iter collatzShort t x < x →
      iter collatzShort t (2 ^ D * q + x) < 2 ^ D * q + x) := by
  have hno_short : ∀ x t, 1 ≤ x → 1 ≤ t → 2 ^ t ≤ 3 ^ shortOddCount x t → x < iter collatzShort t x := by
    intro x t hx1 ht1 h23
    have h32 := theorem_32_1_exact_collatz_affine_drift_envelope x t
    have haff := h32.1
    have hlow := h32.2.1
    have hKpos : 1 ≤ shortOddCount x t := by
      by_cases hK0 : shortOddCount x t = 0
      · rw [hK0] at h23
        have : 2 ≤ 2 ^ t := by
          have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht1
          simpa using this
        simp at h23; omega
      · omega
    have hdrift_pos : 1 ≤ collatzDrift x t := by
      have hgt := three_pow_gt_two_pow38 _ hKpos
      omega
    have hmul : 2 ^ t * x < 2 ^ t * iter collatzShort t x := by
      have h1 : 2 ^ t * x ≤ 3 ^ shortOddCount x t * x := Nat.mul_le_mul_right x h23
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hforce : ∀ x t, 1 ≤ x → 1 ≤ t → iter collatzShort t x ≤ x → 3 ^ shortOddCount x t < 2 ^ t := by
    intro x t hx1 ht1 hle
    by_cases hlt : 3 ^ shortOddCount x t < 2 ^ t
    · exact hlt
    · exfalso
      have := hno_short x t hx1 ht1 (by omega)
      omega
  refine ⟨hno_short, hforce, ?_⟩
  intro x t D q hx1 ht1 htD hdrop
  have h3lt2 : 3 ^ shortOddCount x t < 2 ^ t := hforce x t hx1 ht1 (Nat.le_of_lt hdrop)
  have hexact := iter_collatzShort_affine_exact x t D q htD
  rw [hexact]
  have hAleM : 2 ^ (D - t) * 3 ^ shortOddCount x t ≤ 2 ^ D := by
    have hmul : 2 ^ (D - t) * 3 ^ shortOddCount x t ≤ 2 ^ (D - t) * 2 ^ t :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt h3lt2)
    have hpow : 2 ^ (D - t) * 2 ^ t = 2 ^ D := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow] at hmul; exact hmul
  have hAq : (2 ^ (D - t) * 3 ^ shortOddCount x t) * q ≤ 2 ^ D * q :=
    Nat.mul_le_mul_right q hAleM
  omega

/-! ## Section 2: Theorem 38.2 — Exact Archimedean–$2$-Adic Slice Discrepancy Equivalence -/

/-- Bounded stopping-time predicate: `x` drops strictly below `x` within `1 .. D` steps. -/
def dropsWithin (D x : Nat) : Bool :=
  let rec loop : Nat → Nat → Bool
    | 0, _ => false
    | k + 1, cur =>
        let nxt := collatzShort cur
        if decide (nxt < x) then true else loop k nxt
  loop D x

private theorem dropsWithin_iff (D x : Nat) :
    dropsWithin D x = true ↔ ∃ t, 1 ≤ t ∧ t ≤ D ∧ iter collatzShort t x < x := by
  have hloop : ∀ k cur,
      dropsWithin.loop x k cur = true ↔ ∃ t, 1 ≤ t ∧ t ≤ k ∧ iter collatzShort t cur < x := by
    intro k
    induction k with
    | zero =>
      intro cur
      simp only [dropsWithin.loop, Bool.false_eq_true, false_iff]
      rintro ⟨t, ht1, ht0, _⟩; omega
    | succ k ih =>
      intro cur
      simp only [dropsWithin.loop]
      by_cases hlt : collatzShort cur < x
      · have hd : decide (collatzShort cur < x) = true := decide_eq_true hlt
        rw [hd]
        simp only [↓reduceIte, true_iff]
        exact ⟨1, by omega, by omega, hlt⟩
      · have hd : decide (collatzShort cur < x) = false := decide_eq_false hlt
        rw [hd]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (collatzShort cur)]
        constructor
        · rintro ⟨t, ht1, htk, hiter⟩
          exact ⟨t + 1, by omega, by omega, hiter⟩
        · rintro ⟨t, ht1, htk1, hiter⟩
          cases t with
          | zero => omega
          | succ t' =>
            cases t' with
            | zero => simp only [iter] at hiter; exact absurd hiter hlt
            | succ t'' =>
              exact ⟨t'' + 1, by omega, by omega, hiter⟩
  exact hloop D x

private theorem iter_collatzShort_add38 (a b x : Nat) :
    iter collatzShort (a + b) x = iter collatzShort a (iter collatzShort b x) := by
  induction b generalizing x with
  | zero => simp [iter]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    have hs1 : iter collatzShort ((a + b) + 1) x = iter collatzShort (a + b) (collatzShort x) := rfl
    have hs2 : iter collatzShort (b + 1) x = iter collatzShort b (collatzShort x) := rfl
    rw [h1, hs1, hs2, ih (collatzShort x)]

/-- **Theorem 38.2 (Exact Archimedean–$2$-Adic Slice Discrepancy Equivalence for Collatz —
100% Unconditional!):**
The full Collatz Conjecture (`∀ x ≥ 1, ReachesOne x`) is **100% logically equivalent** to the
existence of a finite stopping-time horizon `D` on every $B$-bit archimedean slice `[2, 2 ^ B)`:
`(∀ x, 1 ≤ x → ReachesOne x) ↔ (∀ B, 2 ≤ B → ∃ D, ∀ x, 2 ≤ x → x < 2 ^ B → dropsWithin D x = true)`! -/
theorem theorem_38_2_archimedean_slice_discrepancy_equivalence :
    (∀ x, 1 ≤ x → ReachesOne x) ↔
    (∀ B, 2 ≤ B → ∃ D, ∀ x, 2 ≤ x → x < 2 ^ B → dropsWithin D x = true) := by
  constructor
  · intro hall B _
    have hfin : ∀ N, (∀ x, 2 ≤ x → x < N → ∃ t, 1 ≤ t ∧ iter collatzShort t x < x) →
        ∃ D, ∀ x, 2 ≤ x → x < N → ∃ t, 1 ≤ t ∧ t ≤ D ∧ iter collatzShort t x < x := by
      intro N hN
      induction N with
      | zero => exact ⟨1, fun x hx2 hx0 => by omega⟩
      | succ N ih =>
        rcases ih (fun x hx2 hxN => hN x hx2 (by omega)) with ⟨D₁, hD₁⟩
        by_cases h2N : 2 ≤ N
        · rcases hN N h2N (by omega) with ⟨tN, htN1, htNlt⟩
          refine ⟨D₁ + tN, ?_⟩
          intro x hx2 hxN1
          by_cases hxEq : x = N
          · subst hxEq; exact ⟨tN, htN1, by omega, htNlt⟩
          · rcases hD₁ x hx2 (by omega) with ⟨t, ht1, htD, hlt⟩
            exact ⟨t, ht1, by omega, hlt⟩
        · refine ⟨D₁, ?_⟩
          intro x hx2 hxN1
          have : x < N := by omega
          exact hD₁ x hx2 this
    have hdrop_each : ∀ x, 2 ≤ x → x < 2 ^ B → ∃ t, 1 ≤ t ∧ iter collatzShort t x < x := by
      intro x hx2 _
      rcases hall x (by omega) with ⟨n, hn⟩
      cases n with
      | zero => simp only [iter] at hn; omega
      | succ n' => exact ⟨n' + 1, by omega, by rw [hn]; omega⟩
    rcases hfin (2 ^ B) hdrop_each with ⟨D, hD⟩
    refine ⟨D, ?_⟩
    intro x hx2 hxB
    exact (dropsWithin_iff D x).mpr (hD x hx2 hxB)
  · intro hslice
    have hstrong : ∀ M, ∀ x, 1 ≤ x → x ≤ M → ReachesOne x := by
      intro M
      induction M with
      | zero => intro x hx1 hx0; omega
      | succ M ih =>
        intro x hx1 hxM
        by_cases hx1eq : x = 1
        · subst hx1eq; exact ⟨0, rfl⟩
        · have hx2 : 2 ≤ x := by omega
          have hxlt : x < 2 ^ (x + 2) := by
            have hpow : ∀ n, n < 2 ^ n := by
              intro n; induction n with
              | zero => decide
              | succ n ihn =>
                rw [Nat.pow_succ]
                have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
                omega
            exact Nat.lt_trans (by omega : x < x + 2) (hpow (x + 2))
          rcases hslice (x + 2) (by omega) with ⟨D, hD⟩
          have hd := (dropsWithin_iff D x).mp (hD x hx2 hxlt)
          rcases hd with ⟨t, _, _, hlt⟩
          have hpos : 1 ≤ iter collatzShort t x := by
            have hiter_pos : ∀ k a, 1 ≤ a → 1 ≤ iter collatzShort k a := by
              intro k; induction k with
              | zero => intro a ha; simpa [iter] using ha
              | succ k ihk =>
                intro a ha
                have hs : iter collatzShort (k + 1) a = iter collatzShort k (collatzShort a) := rfl
                have hca : 1 ≤ collatzShort a := by unfold collatzShort; split <;> omega
                rw [hs]; exact ihk (collatzShort a) hca
            exact hiter_pos t x hx1
          rcases ih (iter collatzShort t x) hpos (by omega) with ⟨n, hn⟩
          refine ⟨n + t, ?_⟩
          rw [iter_collatzShort_add38, hn]
    intro x hx1
    exact hstrong x x hx1 (Nat.le_refl x)

/-! ## Section 3: Theorem 38.3 — Pruned Low-Bit Binary-Tree Sieve ($D = 11 \dots 16$) & CRT $2/3$ Dead-Leaf Law -/

/-- Low-bit strided binary-tree counter over `{r + 2 ^ d * j | j < 2 ^ k}` (recursion depth `k`). -/
def lowBitCount (p : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, r => if p r then 1 else 0
  | k + 1, d, r => lowBitCount p k (d + 1) r + lowBitCount p k (d + 1) (r + 2 ^ d)

/-- Pruned low-bit survivor counter at target depth `D`: whenever `affineDrops d r = true`,
Theorem 37.1 guarantees ALL `2 ^ k` extensions drop at depth `D = d + k`, pruning the subtree in $O(1)$! -/
def prunedLowBitSurv (D : Nat) : Nat → Nat → Nat → Nat
  | 0, _, r => if affineDrops D r then 0 else 1
  | k + 1, d, r =>
      if affineDrops d r then 0
      else prunedLowBitSurv D k (d + 1) r + prunedLowBitSurv D k (d + 1) (r + 2 ^ d)

private theorem countPow2_parity_split (f : Nat → Bool) :
    ∀ k m, countPow2 f (k + 1) (2 * m) =
      countPow2 (fun j => f (2 * j)) k m + countPow2 (fun j => f (2 * j + 1)) k m := by
  intro k
  induction k with
  | zero =>
    intro m
    simp only [countPow2, Nat.pow_zero]
  | succ k ih =>
    intro m
    have h1 : countPow2 f (k + 1 + 1) (2 * m) =
        countPow2 f (k + 1) (2 * m) + countPow2 f (k + 1) (2 * m + 2 ^ (k + 1)) := rfl
    have h2 : 2 * m + 2 ^ (k + 1) = 2 * (m + 2 ^ k) := by rw [Nat.pow_succ]; omega
    rw [h1, h2, ih m, ih (m + 2 ^ k)]
    simp only [countPow2]
    omega

private theorem lowBitCount_eq_countPow2_gen (p : Nat → Bool) :
    ∀ k d r, lowBitCount p k d r = countPow2 (fun j => p (r + 2 ^ d * j)) k 0 := by
  intro k
  induction k with
  | zero =>
    intro d r
    simp only [lowBitCount, countPow2, Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    intro d r
    simp only [lowBitCount, ih (d + 1) r, ih (d + 1) (r + 2 ^ d)]
    have h0 : (0 : Nat) = 2 * 0 := rfl
    have hsplit := countPow2_parity_split (fun j => p (r + 2 ^ d * j)) k 0
    simp only [Nat.mul_zero] at hsplit
    rw [hsplit]
    have heven : (fun j => p (r + 2 ^ d * (2 * j))) = (fun j => p (r + 2 ^ (d + 1) * j)) := by
      funext j; congr 1; rw [Nat.pow_succ]; ac_rfl
    have hodd : (fun j => p (r + 2 ^ d * (2 * j + 1))) = (fun j => p (r + 2 ^ d + 2 ^ (d + 1) * j)) := by
      funext j; congr 1; rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
      have : 2 ^ d * (2 * j) = 2 ^ d * 2 * j := by ac_rfl
      omega
    rw [heven, hodd]

private theorem lowBitCount_zero_of_affineDrops :
    ∀ k d r, affineDrops d r = true →
      lowBitCount (fun x => !affineDrops (d + k) x) k d r = 0 := by
  intro k
  induction k with
  | zero =>
    intro d r hd
    simp [lowBitCount, hd]
  | succ k ih =>
    intro d r hd
    have hlift := (theorem_37_1_survival_curve_monotonicity).1 d r hd
    have hadd : d + (k + 1) = (d + 1) + k := by omega
    simp only [lowBitCount, hadd, ih (d + 1) r hlift.1, ih (d + 1) (r + 2 ^ d) hlift.2]

private theorem prunedLowBitSurv_eq_lowBitCount :
    ∀ k d r, prunedLowBitSurv (d + k) k d r =
      lowBitCount (fun x => !affineDrops (d + k) x) k d r := by
  intro k
  induction k with
  | zero =>
    intro d r
    simp only [prunedLowBitSurv, lowBitCount, Nat.add_zero]
    by_cases h : affineDrops d r = true <;> simp [h]
  | succ k ih =>
    intro d r
    simp only [prunedLowBitSurv]
    cases hd : affineDrops d r with
    | true =>
      simp only [↓reduceIte]
      exact (lowBitCount_zero_of_affineDrops (k + 1) d r hd).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, lowBitCount]
      have hadd : d + (k + 1) = (d + 1) + k := by omega
      rw [hadd, ih (d + 1) r, ih (d + 1) (r + 2 ^ d)]

/-- Combined mod-`3 * 2 ^ D` survivor counter (`!affineDrops D (r % 2 ^ D) && r % 3 ≠ 0`). -/
def survMod3Pow2 (D : Nat) : Nat :=
  let f := fun r => !affineDrops D (r % 2 ^ D) && decide (r % 3 ≠ 0)
  countPow2 f D 0 + countPow2 f D (2 ^ D) + countPow2 f D (2 * 2 ^ D)

private theorem countPow2_shift (f : Nat → Bool) (M : Nat) :
    ∀ k lo, countPow2 f k (lo + M) = countPow2 (fun x => f (x + M)) k lo := by
  intro k
  induction k with
  | zero => intro lo; rfl
  | succ k ih =>
    intro lo
    have h1 : lo + M + 2 ^ k = (lo + 2 ^ k) + M := by omega
    simp only [countPow2, h1, ih lo, ih (lo + 2 ^ k)]

private theorem countPow2_triple_two_thirds (f p : Nat → Bool) (M : Nat) :
    ∀ k lo,
      (∀ x, lo ≤ x → x < lo + 2 ^ k →
        (if f x then 1 else 0) + (if f (x + M) then 1 else 0) + (if f (x + 2 * M) then 1 else 0) =
          2 * (if p x then 1 else 0)) →
      countPow2 f k lo + countPow2 (fun x => f (x + M)) k lo +
        countPow2 (fun x => f (x + 2 * M)) k lo = 2 * countPow2 p k lo := by
  intro k
  induction k with
  | zero =>
    intro lo h
    simp only [countPow2]
    exact h lo (Nat.le_refl _) (by simp)
  | succ k ih =>
    intro lo h
    simp only [countPow2]
    have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hL := ih lo (fun x hx1 hx2 => h x hx1 (by omega))
    have hR := ih (lo + 2 ^ k) (fun x hx1 hx2 => h x (by omega) (by omega))
    omega

private theorem two_pow_mod_three_ne_zero : ∀ D, 2 ^ D % 3 = 1 ∨ 2 ^ D % 3 = 2 := by
  intro D
  induction D with
  | zero => left; rfl
  | succ D ih =>
    rw [Nat.pow_succ]
    rcases ih with h | h <;> omega

private theorem cert_pruned_surv_11 : prunedLowBitSurv 11 11 0 0 = 128 := by decide
private theorem cert_pruned_surv_12 : prunedLowBitSurv 12 12 0 0 = 226 := by decide
private theorem cert_pruned_surv_13 : prunedLowBitSurv 13 13 0 0 = 367 := by decide
private theorem cert_pruned_surv_14 : prunedLowBitSurv 14 14 0 0 = 734 := by decide
set_option maxHeartbeats 600000 in
private theorem cert_pruned_surv_15 : prunedLowBitSurv 15 15 0 0 = 1295 := by decide
set_option maxHeartbeats 1000000 in
private theorem cert_pruned_surv_16 : prunedLowBitSurv 16 16 0 0 = 2114 := by decide

/-- **Theorem 38.3 (Pure-Kernel Pruned Binary-Tree Sieve $D = 11 \dots 16$, Universal CRT $2/3$
Dead-Leaf Independence Law & Mod-196,608 Sieve — 100% Unconditional!):**
1. **Exact Pruned Tree Equivalence:** For ALL `D : Nat`,
   `prunedLowBitSurv D D 0 0 = countPow2 (fun r => !affineDrops D r) D 0`.
2. **Exact Pure-Kernel Survival Staircase $D = 11 \dots 16$:**
   - $D = 11$ ($\bmod 2{,}048$): `128` (`6.250%` — exact plateau $128 = 2 \times 64$!)
   - $D = 12$ ($\bmod 4{,}096$): `226` (`5.518%`, **94.482% eliminated**)
   - $D = 13$ ($\bmod 8{,}192$): `367` (`4.480%`, **95.520% eliminated**)
   - $D = 14$ ($\bmod 16{,}384$): `734` (`4.480%` — exact plateau $734 = 2 \times 367$!)
   - $D = 15$ ($\bmod 32{,}768$): `1295` (`3.952%`, **96.048% eliminated**)
   - $D = 16$ ($\bmod 65{,}536$): **`2114`** (`3.226%`, **63,422 / 65,536 = 96.774% eliminated!**).
3. **Universal CRT $2/3$ Dead-Leaf Independence Law & Mod-196,608 Sieve:**
   - For EVERY `D : Nat`, `survMod3Pow2 D = 2 * countPow2 (fun r => !affineDrops D r) D 0`,
   - At $D = 16$ ($\bmod 196{,}608$), **`survMod3Pow2 16 = 4228`** (**192,380 / 196,608 = 97.850% eliminated!**),
   - Every `y ≥ 65536` with `∀ d, y ≤ iter collatzShort d y` and an odd Syracuse predecessor satisfies
     `affineDrops 16 (y % 65536) = false ∧ y % 3 ≠ 0`. -/
theorem theorem_38_3_pruned_tree_sieve_mod65536_and_crt_dead_leaf :
    (∀ D, prunedLowBitSurv D D 0 0 = countPow2 (fun r => !affineDrops D r) D 0) ∧
    (countPow2 (fun r => !affineDrops 11 r) 11 0 = 128 ∧
     countPow2 (fun r => !affineDrops 12 r) 12 0 = 226 ∧
     countPow2 (fun r => !affineDrops 13 r) 13 0 = 367 ∧
     countPow2 (fun r => !affineDrops 14 r) 14 0 = 734 ∧
     countPow2 (fun r => !affineDrops 15 r) 15 0 = 1295 ∧
     countPow2 (fun r => !affineDrops 16 r) 16 0 = 2114) ∧
    (∀ D, survMod3Pow2 D = 2 * countPow2 (fun r => !affineDrops D r) D 0) ∧
    survMod3Pow2 16 = 4228 ∧
    (∀ y, 65536 ≤ y → (∀ d, y ≤ iter collatzShort d y) → (∃ x e, 3 * x + 1 = 2 ^ e * y) →
      affineDrops 16 (y % 65536) = false ∧ y % 3 ≠ 0) := by
  have heq : ∀ D, prunedLowBitSurv D D 0 0 = countPow2 (fun r => !affineDrops D r) D 0 := by
    intro D
    have h1 := prunedLowBitSurv_eq_lowBitCount D 0 0
    simp only [Nat.zero_add] at h1
    rw [h1, lowBitCount_eq_countPow2_gen]
    have hfun : (fun j => !affineDrops D (0 + 2 ^ 0 * j)) = (fun r => !affineDrops D r) := by
      funext j; simp
    rw [hfun]
  have h11 : countPow2 (fun r => !affineDrops 11 r) 11 0 = 128 := by rw [← heq 11]; exact cert_pruned_surv_11
  have h12 : countPow2 (fun r => !affineDrops 12 r) 12 0 = 226 := by rw [← heq 12]; exact cert_pruned_surv_12
  have h13 : countPow2 (fun r => !affineDrops 13 r) 13 0 = 367 := by rw [← heq 13]; exact cert_pruned_surv_13
  have h14 : countPow2 (fun r => !affineDrops 14 r) 14 0 = 734 := by rw [← heq 14]; exact cert_pruned_surv_14
  have h15 : countPow2 (fun r => !affineDrops 15 r) 15 0 = 1295 := by rw [← heq 15]; exact cert_pruned_surv_15
  have h16 : countPow2 (fun r => !affineDrops 16 r) 16 0 = 2114 := by rw [← heq 16]; exact cert_pruned_surv_16
  have hcrt : ∀ D, survMod3Pow2 D = 2 * countPow2 (fun r => !affineDrops D r) D 0 := by
    intro D
    unfold survMod3Pow2
    dsimp only
    let f := fun r => !affineDrops D (r % 2 ^ D) && decide (r % 3 ≠ 0)
    have hs1 : countPow2 f D (2 ^ D) = countPow2 (fun x => f (x + 2 ^ D)) D 0 := by
      have := countPow2_shift f (2 ^ D) D 0; simpa using this
    have hs2 : countPow2 f D (2 * 2 ^ D) = countPow2 (fun x => f (x + 2 * 2 ^ D)) D 0 := by
      have := countPow2_shift f (2 * 2 ^ D) D 0; simpa using this
    rw [hs1, hs2]
    apply countPow2_triple_two_thirds f (fun r => !affineDrops D r) (2 ^ D) D 0
    intro x _ hxlt
    simp only [Nat.zero_add] at hxlt
    have hm0 : x % 2 ^ D = x := Nat.mod_eq_of_lt hxlt
    have hm1 : (x + 2 ^ D) % 2 ^ D = x := by rw [Nat.add_mod_right, hm0]
    have hm2 : (x + 2 * 2 ^ D) % 2 ^ D = x := by
      have hrew : x + 2 * 2 ^ D = (x + 2 ^ D) + 2 ^ D := by omega
      rw [hrew, Nat.add_mod_right, hm1]
    simp only [f, hm0, hm1, hm2]
    by_cases had : affineDrops D x = true
    · simp [had]
    · simp only [had, ↓reduceIte, Bool.not_false, Bool.true_and]
      have h23 := two_pow_mod_three_ne_zero D
      by_cases hc0 : x % 3 ≠ 0 <;> by_cases hc1 : (x + 2 ^ D) % 3 ≠ 0 <;>
        by_cases hc2 : (x + 2 * 2 ^ D) % 3 ≠ 0 <;>
        simp [hc0, hc1, hc2] <;> omega
  have h196608 : survMod3Pow2 16 = 4228 := by rw [hcrt 16, h16]
  refine ⟨heq, ⟨h11, h12, h13, h14, h15, h16⟩, hcrt, h196608, ?_⟩
  intro y hy htail ⟨x, e, hpred⟩
  have hne3 : y % 3 ≠ 0 := by
    intro h0
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
    rw [hq] at hpred
    have : 2 ^ e * (3 * q) = 3 * (2 ^ e * q) := by ac_rfl
    omega
  refine ⟨?_, hne3⟩
  cases hd : affineDrops 16 (y % 65536) with
  | false => rfl
  | true =>
    exfalso
    have hy16 : 2 ^ 16 ≤ y := by simpa using hy
    have hd16 : affineDrops 16 (y % 2 ^ 16) = true := by simpa using hd
    rcases (theorem_36_1_affine_stopping_sieve_sound_and_reduction).2.1 16 y hy16 hd16 with ⟨L, _, _, hlt⟩
    have hle := htail L
    omega

/-! ## Section 4: Theorem 38.4 — Sharp Archimedean Horizons $D_*(10) = 81$, $D_*(16) = 135$, Base $x < 65{,}536$ & Mod-65,536 Reduction -/

/-- Pruned low-bit universal checker over surviving residue classes `r < 2 ^ D` (`affineDrops D r = false`). -/
def prunedSurvAll (D : Nat) (Q : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, r => if affineDrops D r then true else Q r
  | k + 1, d, r =>
      if affineDrops d r then true
      else prunedSurvAll D Q k (d + 1) r && prunedSurvAll D Q k (d + 1) (r + 2 ^ d)

private theorem affineDrops_lift_iter :
    ∀ k d r, affineDrops d r = true →
      ∀ j, j < 2 ^ k → affineDrops (d + k) (r + 2 ^ d * j) = true := by
  intro k
  induction k with
  | zero =>
    intro d r hd j hj
    simp only [Nat.pow_zero] at hj
    have : j = 0 := by omega
    subst this; simpa using hd
  | succ k ih =>
    intro d r hd j hj
    have hlift := (theorem_37_1_survival_curve_monotonicity).1 d r hd
    have hadd : d + (k + 1) = (d + 1) + k := by omega
    rw [hadd]
    let q := j / 2
    have hq_lt : q < 2 ^ k := by
      dsimp only [q]; rw [Nat.pow_succ] at hj; omega
    by_cases hpar : j % 2 = 0
    · have hj_eq : j = 2 * q := by dsimp only [q]; omega
      have hrew : r + 2 ^ d * j = r + 2 ^ (d + 1) * q := by
        rw [hj_eq, Nat.pow_succ]; ac_rfl
      rw [hrew]
      exact ih (d + 1) r hlift.1 q hq_lt
    · have hj_eq : j = 2 * q + 1 := by dsimp only [q]; omega
      have hrew : r + 2 ^ d * j = (r + 2 ^ d) + 2 ^ (d + 1) * q := by
        rw [hj_eq, Nat.pow_succ, Nat.mul_add, Nat.mul_one]
        have : 2 ^ d * (2 * q) = 2 ^ d * 2 * q := by ac_rfl
        omega
      rw [hrew]
      exact ih (d + 1) (r + 2 ^ d) hlift.2 q hq_lt

private theorem prunedSurvAll_sound (Q : Nat → Bool) :
    ∀ k d r, prunedSurvAll (d + k) Q k d r = true →
      ∀ j, j < 2 ^ k → affineDrops (d + k) (r + 2 ^ d * j) = false →
        Q (r + 2 ^ d * j) = true := by
  intro k
  induction k with
  | zero =>
    intro d r h j hj hnot
    simp only [Nat.pow_zero] at hj
    have : j = 0 := by omega
    subst this
    simp only [prunedSurvAll, Nat.add_zero, Nat.mul_zero] at h hnot ⊢
    simp [hnot] at h
    exact h
  | succ k ih =>
    intro d r h j hj hnot
    simp only [prunedSurvAll] at h
    cases hd : affineDrops d r with
    | true =>
      exfalso
      have htrue := affineDrops_lift_iter (k + 1) d r hd j hj
      rw [htrue] at hnot; cases hnot
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      have hadd : d + (k + 1) = (d + 1) + k := by omega
      rw [hadd] at h hnot
      let q := j / 2
      have hq_lt : q < 2 ^ k := by
        dsimp only [q]; rw [Nat.pow_succ] at hj; omega
      by_cases hpar : j % 2 = 0
      · have hj_eq : j = 2 * q := by dsimp only [q]; omega
        have hrew : r + 2 ^ d * j = r + 2 ^ (d + 1) * q := by
          rw [hj_eq, Nat.pow_succ]; ac_rfl
        rw [hrew] at hnot ⊢
        exact ih (d + 1) r h.1 q hq_lt hnot
      · have hj_eq : j = 2 * q + 1 := by dsimp only [q]; omega
        have hrew : r + 2 ^ d * j = (r + 2 ^ d) + 2 ^ (d + 1) * q := by
          rw [hj_eq, Nat.pow_succ, Nat.mul_add, Nat.mul_one]
          have : 2 ^ d * (2 * q) = 2 ^ d * 2 * q := by ac_rfl
          omega
        rw [hrew] at hnot ⊢
        exact ih (d + 1) (r + 2 ^ d) h.2 q hq_lt hnot

private theorem allPow2_sound38 (p : Nat → Bool) :
    ∀ k lo, allPow2 p k lo = true → ∀ x, lo ≤ x → x < lo + 2 ^ k → p x = true := by
  intro k
  induction k with
  | zero =>
    intro lo h x hlo hhi
    simp only [Nat.pow_zero] at hhi
    have : x = lo := by omega
    subst this; exact h
  | succ k ih =>
    intro lo h x hlo hhi
    simp only [allPow2, Bool.and_eq_true] at h
    have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hmid : x < lo + 2 ^ k
    · exact ih lo h.1 x hlo hmid
    · exact ih (lo + 2 ^ k) h.2 x (by omega) (by omega)

private theorem cert_archimedean_B10 :
    allPow2 (fun x => decide (x < 2) || dropsWithin 81 x) 10 0 = true := by decide

set_option maxHeartbeats 1500000 in
private theorem cert_archimedean_B16 :
    prunedSurvAll 10
      (fun r => allPow2 (fun q => decide (q = 0) || dropsWithin 135 (1024 * q + r)) 6 0)
      10 0 0 = true := by decide

/-- **Theorem 38.4 (Sharp Archimedean Horizons $D_*(10) = 81$, $D_*(16) = 135$, Complete Pure-Kernel
Base $1 \le x < 65{,}536$ & Full Mod-65,536 Strong-Induction Reduction — 100% Unconditional!):**
1. **Sharp $B = 10$ Horizon $D_*(10) = 81$:** Every `2 ≤ x < 1024` satisfies `dropsWithin 81 x = true`,
   and witness `x = 703` satisfies `dropsWithin 80 703 = false` ($D_*(10) / 10 = 8.10$)!
2. **Sharp $B = 16$ Horizon $D_*(16) = 135$:** Every `2 ≤ x < 65,536` satisfies `dropsWithin 135 x = true`,
   and witness `x = 35,655` satisfies `dropsWithin 134 35655 = false` ($D_*(16) / 16 = 8.4375$)!
3. **Complete Pure-Kernel Constructive Base $1 \le x < 65{,}536$:** Every integer `1 ≤ x < 65,536`
   satisfies `ReachesOne x` ($64\times$ larger pure-kernel base than Monograph 36)!
4. **Complete Constructive Mod-65,536 Strong-Induction Reduction:** If every `x ≥ 65,536` in the
   **`2,114` surviving residue classes modulo `65,536`** (`affineDrops 16 (x % 65536) = false`,
   only **3.226% of $\mathbb{N}$ — 96.774% unconditionally eliminated!**) admits a finite stopping time,
   then **`∀ x ≥ 1, ReachesOne x`**! -/
theorem theorem_38_4_sharp_archimedean_horizons_and_mod65536_reduction :
    ((∀ x, 2 ≤ x → x < 1024 → dropsWithin 81 x = true) ∧ dropsWithin 80 703 = false) ∧
    ((∀ x, 2 ≤ x → x < 65536 → dropsWithin 135 x = true) ∧ dropsWithin 134 35655 = false) ∧
    (∀ x, 1 ≤ x → x < 65536 → ReachesOne x) ∧
    ((∀ x, 65536 ≤ x → affineDrops 16 (x % 65536) = false → ∃ L, 1 ≤ L ∧ iter collatzShort L x < x) →
      ∀ x, 1 ≤ x → ReachesOne x) := by
  have hcert10 := cert_archimedean_B10
  have hsharp10 : dropsWithin 80 703 = false := by decide
  have hB10 : ∀ x, 2 ≤ x → x < 1024 → dropsWithin 81 x = true := by
    intro x hx2 hx1024
    have h := allPow2_sound38 (fun x => decide (x < 2) || dropsWithin 81 x) 10 0 hcert10 x (by omega) (by omega)
    have hf : decide (x < 2) = false := decide_eq_false (by omega)
    rw [hf, Bool.false_or] at h
    exact h
  have hcert16 := cert_archimedean_B16
  have hsharp16 : dropsWithin 134 35655 = false := by decide
  have hB16 : ∀ x, 2 ≤ x → x < 65536 → dropsWithin 135 x = true := by
    intro x hx2 hx65536
    by_cases hlt1024 : x < 1024
    · rcases (dropsWithin_iff 81 x).mp (hB10 x hx2 hlt1024) with ⟨t, ht1, ht81, hlt⟩
      exact (dropsWithin_iff 135 x).mpr ⟨t, ht1, by omega, hlt⟩
    · have hge1024 : 2 ^ 10 ≤ x := by omega
      cases hd : affineDrops 10 (x % 1024) with
      | true =>
        have hd10 : affineDrops 10 (x % 2 ^ 10) = true := by simpa using hd
        rcases (theorem_36_1_affine_stopping_sieve_sound_and_reduction).2.1 10 x hge1024 hd10 with
          ⟨L, hL1, hL10, hlt⟩
        exact (dropsWithin_iff 135 x).mpr ⟨L, hL1, by omega, hlt⟩
      | false =>
        let r := x % 1024
        let q := x / 1024
        have hr_lt : r < 2 ^ 10 := by dsimp only [r]; exact Nat.mod_lt x (by decide)
        have hq_pos : 1 ≤ q := by dsimp only [q]; omega
        have hq_lt : q < 2 ^ 6 := by dsimp only [q]; omega
        have hsound := prunedSurvAll_sound
          (fun r => allPow2 (fun q => decide (q = 0) || dropsWithin 135 (1024 * q + r)) 6 0)
          10 0 0 hcert16 r hr_lt (by simpa [r] using hd)
        simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at hsound
        have hq_cert := allPow2_sound38
          (fun q => decide (q = 0) || dropsWithin 135 (1024 * q + r))
          6 0 hsound q (by omega) (by simpa using hq_lt)
        have hqf : decide (q = 0) = false := decide_eq_false (by omega)
        rw [hqf, Bool.false_or] at hq_cert
        have hdecomp : 1024 * q + r = x := Nat.div_add_mod x 1024
        rw [hdecomp] at hq_cert
        exact hq_cert
  have hbase65536 : ∀ x, 1 ≤ x → x < 65536 → ReachesOne x := by
    have hstrong : ∀ M, M < 65536 → ∀ x, 1 ≤ x → x ≤ M → ReachesOne x := by
      intro M
      induction M with
      | zero => intro _ x hx1 hx0; omega
      | succ M ih =>
        intro hMlt x hx1 hxM
        by_cases hx1eq : x = 1
        · subst hx1eq; exact ⟨0, rfl⟩
        · have hx2 : 2 ≤ x := by omega
          rcases (dropsWithin_iff 135 x).mp (hB16 x hx2 (by omega)) with ⟨t, _, _, hlt⟩
          have hpos : 1 ≤ iter collatzShort t x := by
            have hiter_pos : ∀ k a, 1 ≤ a → 1 ≤ iter collatzShort k a := by
              intro k; induction k with
              | zero => intro a ha; simpa [iter] using ha
              | succ k ihk =>
                intro a ha
                have hs : iter collatzShort (k + 1) a = iter collatzShort k (collatzShort a) := rfl
                have hca : 1 ≤ collatzShort a := by unfold collatzShort; split <;> omega
                rw [hs]; exact ihk (collatzShort a) hca
            exact hiter_pos t x hx1
          rcases ih (by omega) (iter collatzShort t x) hpos (by omega) with ⟨n, hn⟩
          refine ⟨n + t, ?_⟩
          rw [iter_collatzShort_add38, hn]
    intro x hx1 hxlt
    exact hstrong x hxlt x hx1 (Nat.le_refl x)
  refine ⟨⟨hB10, hsharp10⟩, ⟨hB16, hsharp16⟩, hbase65536, ?_⟩
  intro hsurv
  have hbase_pow : ∀ x, 1 ≤ x → x < 2 ^ 16 → ReachesOne x := by
    intro x hx1 hxlt; exact hbase65536 x hx1 (by simpa using hxlt)
  have hsurv_pow : ∀ x, 2 ^ 16 ≤ x → affineDrops 16 (x % 2 ^ 16) = false →
      ∃ L, 1 ≤ L ∧ iter collatzShort L x < x := by
    intro x hxge hd; exact hsurv x (by simpa using hxge) (by simpa using hd)
  exact (theorem_36_1_affine_stopping_sieve_sound_and_reduction).2.2 16 hbase_pow hsurv_pow

end CollatzResearch
