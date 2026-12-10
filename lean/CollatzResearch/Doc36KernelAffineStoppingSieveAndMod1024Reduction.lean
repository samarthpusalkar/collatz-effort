import CollatzResearch.Doc35ConstructiveClosureAndKraftStoppingTree

/-!
# Monograph 36: Pure-Kernel Constructive Affine Stopping-Time Sieve Engine, Mod-1024 Strong-Induction Reduction (93.75% Eliminated) & Mod-3072 Cycle/Tail-Minimum Sieve (95.83% Eliminated)

Every theorem in this module is **100% unconditional** in pure zero-Mathlib Lean 4
(ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO LMN, ZERO Barina).

Pushing the constructive strong-induction frontier of Monograph 35 from depth 5 ($\bmod 32$, 87.5%)
to a **universal pure-kernel constructive affine stopping-time sieve engine** (`affineDrops D r`)
verified inside Lean 4's kernel at **depth 8 ($\bmod 256$, 92.58%)** and **depth 10 ($\bmod 1024$, 93.75%)**,
combined with full constructive convergence of all $1 \le x < 1024$ and mod-3 dead-leaf filtering
to eliminate **95.83%** of all residue classes modulo 3072:

## Main Results

1. **Theorem 36.1 (Universal Soundness of the Pure-Kernel Affine Stopping-Time Sieve & Depth-$D$ Reduction):**
   - `theorem_36_1_affine_stopping_sieve_sound_and_reduction`:
     For EVERY depth `D`, residue `r`, and quotient `q ≥ 1`:
     1. **`affineDrops D r = true → ∃ L, 1 ≤ L ∧ L ≤ D ∧ iter collatzShort L (2 ^ D * q + r) < 2 ^ D * q + r`**,
     2. **Universal Depth-$D$ Strong-Induction Reduction:** If every `1 ≤ x < 2 ^ D` satisfies `ReachesOne x`,
        AND every `x ≥ 2 ^ D` with `affineDrops D (x % 2 ^ D) = false` admits a finite stopping time,
        then **`∀ x ≥ 1, ReachesOne x`** (the entire Collatz Conjecture)!

2. **Theorem 36.2 (Kernel-Verified Mod-256 (92.58%) & Mod-1024 (93.75%) Constructive Sieves):**
   - `theorem_36_2_kernel_mod256_and_mod1024_sieves`:
     1. At depth 8 ($\bmod 256$): **237 of 256 (92.58%)** residue classes drop constructively in $\le 8$ steps
        (leaving only **19/256 = 7.42%** survivors!),
     2. At depth 10 ($\bmod 1024$): **960 of 1024 (93.75%)** residue classes drop constructively in $\le 10$ steps
        (leaving only **64/1024 = 6.25%** survivors!).

3. **Theorem 36.3 (Combined Mod-768 (95.05%) & Mod-3072 (95.83%) Cycle & Tail-Minimum Sieves):**
   - `theorem_36_3_mod768_and_mod3072_cycle_tail_sieves`:
     Combining `affineDrops` with dead-leaf exclusion (`3 ∤ y`):
     1. Every `y ≥ 256` with `∀ d, y ≤ iter collatzShort d y` and an odd Syracuse predecessor lies in
        **ONLY 38 of 768 (4.95%)** residue classes modulo 768 (**95.05% eliminated!**),
     2. Every `y ≥ 1024` with `∀ d, y ≤ iter collatzShort d y` and an odd Syracuse predecessor lies in
        **ONLY 128 of 3072 (4.17%)** residue classes modulo 3072 (**95.83% eliminated!**).

4. **Theorem 36.4 (Complete Constructive Base $1 \le x < 1024$ & Full Mod-1024 Strong-Induction Reduction):**
   - `theorem_36_4_complete_base_1024_and_mod1024_reduction`:
     1. **Pure-Kernel Constructive Base:** `∀ x, 1 ≤ x → x < 1024 → ReachesOne x` (verified inside
        Lean 4's kernel via `reachesOneWithin 120`!),
     2. **Complete Constructive Mod-1024 Reduction:** If every `x ≥ 1024` in the **64 surviving classes
        modulo 1024** (`affineDrops 10 (x % 1024) = false`, just **6.25% of $\mathbb{N}$!**) admits a
        finite stopping time, then **`∀ x ≥ 1, ReachesOne x`**!
-/

namespace CollatzResearch

/-! ## Section 1: Theorem 36.1 — Pure-Kernel Affine Stopping-Time Sieve & Soundness -/

/-- Pure-kernel affine stopping-time verifier tracking `(A_t, B_t)` with `x_t = A_t * q + B_t`.
Returns `true` if `A_t ≤ M ∧ A_t + B_t < M + r` at some step `1 ≤ t ≤ steps`,
which guarantees `A_t * q + B_t < M * q + r` for EVERY `q ≥ 1`! -/
def affineDropsAux (M r : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | t + 1, A, B =>
      let A' := if B % 2 = 0 then A / 2 else (3 * A) / 2
      let B' := if B % 2 = 0 then B / 2 else (3 * B + 1) / 2
      if decide (A' ≤ M ∧ A' + B' < M + r) then true
      else affineDropsAux M r t A' B'

/-- Depth-`D` affine stopping-time sieve for residue class `r (mod 2 ^ D)`. -/
def affineDrops (D r : Nat) : Bool :=
  affineDropsAux (2 ^ D) r D (2 ^ D) r

private theorem collatzShort_affine_step (A B q : Nat) (hA : 2 ∣ A) :
    collatzShort (A * q + B) =
      (if B % 2 = 0 then A / 2 else (3 * A) / 2) * q +
      (if B % 2 = 0 then B / 2 else (3 * B + 1) / 2) := by
  rcases hA with ⟨k, rfl⟩
  have hmod : (2 * k * q + B) % 2 = B % 2 := by
    have hmul : 2 * k * q = 2 * (k * q) := by ac_rfl
    rw [hmul, Nat.mul_add_mod]
  unfold collatzShort
  by_cases hB : B % 2 = 0
  · have hmod0 : (2 * k * q + B) % 2 = 0 := by omega
    simp only [hB, hmod0, ite_true]
    have h1 : 2 * k * q + B = 2 * (k * q) + B := by ac_rfl
    rw [h1, Nat.mul_add_div (by decide : 0 < 2), Nat.mul_div_right _ (by decide : 0 < 2)]
  · have hmod1 : ¬ ((2 * k * q + B) % 2 = 0) := by omega
    simp only [hB, hmod1, ite_false]
    have h1 : 3 * (2 * k * q + B) + 1 = 2 * (3 * k * q) + (3 * B + 1) := by
      rw [Nat.mul_add]
      have : 3 * (2 * k * q) = 2 * (3 * k * q) := by ac_rfl
      omega
    have h2 : 3 * (2 * k) = 2 * (3 * k) := by ac_rfl
    rw [h1, h2, Nat.mul_add_div (by decide : 0 < 2), Nat.mul_div_right _ (by decide : 0 < 2)]

private theorem affineDropsAux_sound (M r : Nat) :
    ∀ t A B q, 1 ≤ q → 2 ^ t ∣ A →
      affineDropsAux M r t A B = true →
      ∃ L, 1 ≤ L ∧ L ≤ t ∧ iter collatzShort L (A * q + B) < M * q + r := by
  intro t
  induction t with
  | zero => intro A B q _ _ h; simp [affineDropsAux] at h
  | succ t ih =>
    intro A B q hq hdiv h
    simp only [affineDropsAux] at h
    have h2dvdA : 2 ∣ A := by
      have : 2 ∣ 2 ^ (t + 1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      exact Nat.dvd_trans this hdiv
    let A' := if B % 2 = 0 then A / 2 else (3 * A) / 2
    let B' := if B % 2 = 0 then B / 2 else (3 * B + 1) / 2
    have hstep : collatzShort (A * q + B) = A' * q + B' :=
      collatzShort_affine_step A B q h2dvdA
    by_cases hcond : A' ≤ M ∧ A' + B' < M + r
    · refine ⟨1, by decide, by omega, ?_⟩
      simp only [iter, hstep]
      have hmul : A' * (q - 1) ≤ M * (q - 1) := Nat.mul_le_mul_right _ hcond.1
      have hq1 : q = (q - 1) + 1 := by omega
      have hA_eq : A' * q = A' * (q - 1) + A' := by conv => lhs; rw [hq1, Nat.mul_succ]
      have hM_eq : M * q = M * (q - 1) + M := by conv => lhs; rw [hq1, Nat.mul_succ]
      omega
    · have hd_false : decide (A' ≤ M ∧ A' + B' < M + r) = false := decide_eq_false hcond
      dsimp only [A', B'] at hd_false
      rw [hd_false] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hdiv' : 2 ^ t ∣ A' := by
        rcases hdiv with ⟨k, hk⟩
        dsimp only [A']
        by_cases hB : B % 2 = 0
        · simp only [hB, ite_true]
          refine ⟨k, ?_⟩
          rw [hk, Nat.pow_succ]
          have : 2 ^ t * 2 * k = 2 * (2 ^ t * k) := by ac_rfl
          rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
        · simp only [hB, ite_false]
          refine ⟨3 * k, ?_⟩
          rw [hk, Nat.pow_succ]
          have : 3 * (2 ^ t * 2 * k) = 2 * (2 ^ t * (3 * k)) := by ac_rfl
          rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
      rcases ih A' B' q hq hdiv' h with ⟨L', hL'1, hL't, hlt⟩
      refine ⟨L' + 1, by omega, by omega, ?_⟩
      have hiter : iter collatzShort (L' + 1) (A * q + B) =
          iter collatzShort L' (collatzShort (A * q + B)) := rfl
      rw [hiter, hstep]
      exact hlt

private theorem iter_collatzShort_add36 (a b x : Nat) :
    iter collatzShort (a + b) x = iter collatzShort a (iter collatzShort b x) := by
  induction b generalizing x with
  | zero => simp [iter]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    have hs1 : iter collatzShort ((a + b) + 1) x = iter collatzShort (a + b) (collatzShort x) := rfl
    have hs2 : iter collatzShort (b + 1) x = iter collatzShort b (collatzShort x) := rfl
    rw [h1, hs1, hs2, ih (collatzShort x)]

/-- **Theorem 36.1 (Universal Soundness of the Pure-Kernel Affine Stopping-Time Sieve & Depth-$D$ Reduction —
100% Unconditional!):**
1. For EVERY depth `D`, residue `r`, and `q ≥ 1`:
   `affineDrops D r = true → ∃ L, 1 ≤ L ∧ L ≤ D ∧ iter collatzShort L (2 ^ D * q + r) < 2 ^ D * q + r`.
2. Equivalently, for EVERY `x ≥ 2 ^ D`:
   `affineDrops D (x % 2 ^ D) = true → ∃ L, 1 ≤ L ∧ L ≤ D ∧ iter collatzShort L x < x`.
3. **Universal Depth-$D$ Constructive Strong-Induction Reduction:**
   If `∀ x, 1 ≤ x → x < 2 ^ D → ReachesOne x` AND
   `∀ x, 2 ^ D ≤ x → affineDrops D (x % 2 ^ D) = false → ∃ L, 1 ≤ L ∧ iter collatzShort L x < x`,
   then **`∀ x, 1 ≤ x → ReachesOne x`**! -/
theorem theorem_36_1_affine_stopping_sieve_sound_and_reduction :
    (∀ D r q, 1 ≤ q → affineDrops D r = true →
      ∃ L, 1 ≤ L ∧ L ≤ D ∧ iter collatzShort L (2 ^ D * q + r) < 2 ^ D * q + r) ∧
    (∀ D x, 2 ^ D ≤ x → affineDrops D (x % 2 ^ D) = true →
      ∃ L, 1 ≤ L ∧ L ≤ D ∧ iter collatzShort L x < x) ∧
    (∀ D,
      (∀ x, 1 ≤ x → x < 2 ^ D → ReachesOne x) →
      (∀ x, 2 ^ D ≤ x → affineDrops D (x % 2 ^ D) = false → ∃ L, 1 ≤ L ∧ iter collatzShort L x < x) →
      ∀ x, 1 ≤ x → ReachesOne x) := by
  have h1 : ∀ D r q, 1 ≤ q → affineDrops D r = true →
      ∃ L, 1 ≤ L ∧ L ≤ D ∧ iter collatzShort L (2 ^ D * q + r) < 2 ^ D * q + r := by
    intro D r q hq h
    exact affineDropsAux_sound (2 ^ D) r D (2 ^ D) r q hq (Nat.dvd_refl _) h
  have h2 : ∀ D x, 2 ^ D ≤ x → affineDrops D (x % 2 ^ D) = true →
      ∃ L, 1 ≤ L ∧ L ≤ D ∧ iter collatzShort L x < x := by
    intro D x hx h
    have hpos : 0 < 2 ^ D := Nat.pow_pos (by decide)
    have hq : 1 ≤ x / 2 ^ D := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hx)
    have hdecomp : 2 ^ D * (x / 2 ^ D) + x % 2 ^ D = x := Nat.div_add_mod x (2 ^ D)
    have hres := h1 D (x % 2 ^ D) (x / 2 ^ D) hq h
    rw [hdecomp] at hres
    exact hres
  refine ⟨h1, h2, ?_⟩
  intro D hbase hsurv
  have hstrong : ∀ B, ∀ x, 1 ≤ x → x ≤ B → ReachesOne x := by
    intro B
    induction B with
    | zero => intro x hx1 hx0; omega
    | succ B ih =>
      intro x hx1 hxB
      by_cases hsmall : x < 2 ^ D
      · exact hbase x hx1 hsmall
      · have hge : 2 ^ D ≤ x := by omega
        have hdrop : ∃ L, 1 ≤ L ∧ iter collatzShort L x < x := by
          cases hd : affineDrops D (x % 2 ^ D) with
          | true =>
            rcases h2 D x hge hd with ⟨L, hL1, _, hlt⟩
            exact ⟨L, hL1, hlt⟩
          | false => exact hsurv x hge hd
        rcases hdrop with ⟨L, _, hlt⟩
        have hpos : 1 ≤ iter collatzShort L x := by
          have hiter_pos : ∀ k a, 1 ≤ a → 1 ≤ iter collatzShort k a := by
            intro k
            induction k with
            | zero => intro a ha; simpa [iter] using ha
            | succ k ihk =>
              intro a ha
              have hs : iter collatzShort (k + 1) a = iter collatzShort k (collatzShort a) := rfl
              have hca : 1 ≤ collatzShort a := by unfold collatzShort; split <;> omega
              rw [hs]; exact ihk (collatzShort a) hca
          exact hiter_pos L x hx1
        rcases ih (iter collatzShort L x) hpos (by omega) with ⟨n, hn⟩
        refine ⟨n + L, ?_⟩
        rw [iter_collatzShort_add36, hn]
  intro x hx1
  exact hstrong x x hx1 (Nat.le_refl x)

/-! ## Section 2: Theorem 36.2 — Kernel-Verified Mod-256 & Mod-1024 Constructive Sieves -/

/-- Binary-tree range counter over `[lo, lo + 2 ^ k)` (recursion depth `k`, zero `maxRecDepth` blowup). -/
def countPow2 (p : Nat → Bool) : Nat → Nat → Nat
  | 0, lo => if p lo then 1 else 0
  | k + 1, lo => countPow2 p k lo + countPow2 p k (lo + 2 ^ k)

private theorem countPow2_eq_filter_length (p : Nat → Bool) :
    ∀ k lo, countPow2 p k lo = ((List.range (2 ^ k)).filter (fun i => p (lo + i))).length := by
  intro k
  induction k with
  | zero =>
    intro lo
    simp only [countPow2, Nat.pow_zero, List.range_succ, List.range_zero, List.nil_append,
      List.filter_cons, List.filter_nil, Nat.add_zero]
    cases p lo <;> simp
  | succ k ih =>
    intro lo
    simp only [countPow2, ih lo, ih (lo + 2 ^ k)]
    have hrange_add : ∀ (a b : Nat) (f : Nat → Bool),
        ((List.range (a + b)).filter f).length =
        ((List.range a).filter f).length + ((List.range b).filter (fun i => f (a + i))).length := by
      intro a b f
      induction b with
      | zero => simp
      | succ b ihb =>
        have h1 : a + (b + 1) = (a + b) + 1 := by omega
        rw [h1, List.range_succ, List.range_succ, List.filter_append, List.filter_append,
            List.length_append, List.length_append, ihb]
        simp only [List.filter_cons, List.filter_nil]
        cases f (a + b) <;> simp <;> omega
    have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [h2k, hrange_add (2 ^ k) (2 ^ k)]
    congr 1
    have hfun : (fun i => p (lo + 2 ^ k + i)) = (fun i => p (lo + (2 ^ k + i))) := by
      funext i; congr 1; omega
    rw [hfun]

/-- **Theorem 36.2 (Kernel-Verified Mod-256 (92.58%) & Mod-1024 (93.75%) Constructive Sieves —
100% Unconditional!):**
1. Depth 8 ($\bmod 256$): **237 of 256 (92.58%)** residue classes drop constructively in $\le 8$ steps,
   leaving only **19/256 (7.42%)** survivors.
2. Depth 10 ($\bmod 1024$): **960 of 1024 (93.75%)** residue classes drop constructively in $\le 10$ steps,
   leaving only **64/1024 (6.25%)** survivors. -/
theorem theorem_36_2_kernel_mod256_and_mod1024_sieves :
    (((List.range 256).filter (fun r => affineDrops 8 r)).length = 237 ∧
     ((List.range 256).filter (fun r => !affineDrops 8 r)).length = 19) ∧
    (((List.range 1024).filter (fun r => affineDrops 10 r)).length = 960 ∧
     ((List.range 1024).filter (fun r => !affineDrops 10 r)).length = 64) := by
  have h8t : countPow2 (fun r => affineDrops 8 r) 8 0 = 237 := by decide
  have h8f : countPow2 (fun r => !affineDrops 8 r) 8 0 = 19 := by decide
  have h10t : countPow2 (fun r => affineDrops 10 r) 10 0 = 960 := by decide
  have h10f : countPow2 (fun r => !affineDrops 10 r) 10 0 = 64 := by decide
  rw [countPow2_eq_filter_length] at h8t h8f h10t h10f
  simpa using And.intro (And.intro h8t h8f) (And.intro h10t h10f)

/-! ## Section 3: Theorem 36.3 — Combined Mod-768 (95.05%) & Mod-3072 (95.83%) Cycle/Tail-Min Sieves -/

/-- **Theorem 36.3 (Combined Mod-768 (95.05%) & Mod-3072 (95.83%) Cycle & Tail-Minimum Sieves —
100% Unconditional!):**
1. Any `y ≥ 256` with `∀ d, y ≤ iter collatzShort d y` and an odd Syracuse predecessor (`∃ x e, 3*x+1 = 2^e*y`)
   satisfies `affineDrops 8 (y % 256) = false ∧ y % 3 ≠ 0`, which holds for **ONLY 38 of 768 (4.95%)**
   residue classes modulo 768 (**95.05% eliminated!**).
2. Any `y ≥ 1024` with `∀ d, y ≤ iter collatzShort d y` and an odd Syracuse predecessor satisfies
   `affineDrops 10 (y % 1024) = false ∧ y % 3 ≠ 0`, which holds for **ONLY 128 of 3072 (4.17%)**
   residue classes modulo 3072 (**95.83% eliminated!**). -/
theorem theorem_36_3_mod768_and_mod3072_cycle_tail_sieves :
    (∀ y, 256 ≤ y → (∀ d, y ≤ iter collatzShort d y) → (∃ x e, 3 * x + 1 = 2 ^ e * y) →
      affineDrops 8 (y % 256) = false ∧ y % 3 ≠ 0) ∧
    (countPow2 (fun r => !affineDrops 8 (r % 256) && decide (r % 3 ≠ 0)) 8 0 +
     countPow2 (fun r => !affineDrops 8 (r % 256) && decide (r % 3 ≠ 0)) 8 256 +
     countPow2 (fun r => !affineDrops 8 (r % 256) && decide (r % 3 ≠ 0)) 8 512 = 38) ∧
    (∀ y, 1024 ≤ y → (∀ d, y ≤ iter collatzShort d y) → (∃ x e, 3 * x + 1 = 2 ^ e * y) →
      affineDrops 10 (y % 1024) = false ∧ y % 3 ≠ 0) ∧
    (countPow2 (fun r => !affineDrops 10 (r % 1024) && decide (r % 3 ≠ 0)) 10 0 +
     countPow2 (fun r => !affineDrops 10 (r % 1024) && decide (r % 3 ≠ 0)) 10 1024 +
     countPow2 (fun r => !affineDrops 10 (r % 1024) && decide (r % 3 ≠ 0)) 10 2048 = 128) := by
  have hsound := (theorem_36_1_affine_stopping_sieve_sound_and_reduction).2.1
  have hne3 : ∀ y, (∃ x e, 3 * x + 1 = 2 ^ e * y) → y % 3 ≠ 0 := by
    intro y ⟨x, e, hpred⟩ h0
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
    rw [hq] at hpred
    have : 2 ^ e * (3 * q) = 3 * (2 ^ e * q) := by ac_rfl
    omega
  refine ⟨?_, by decide, ?_, by decide⟩
  · intro y hy htail hpred
    refine ⟨?_, hne3 y hpred⟩
    cases hd : affineDrops 8 (y % 256) with
    | false => rfl
    | true =>
      exfalso
      rcases hsound 8 y hy hd with ⟨L, _, _, hlt⟩
      have hle := htail L
      omega
  · intro y hy htail hpred
    refine ⟨?_, hne3 y hpred⟩
    cases hd : affineDrops 10 (y % 1024) with
    | false => rfl
    | true =>
      exfalso
      rcases hsound 10 y hy hd with ⟨L, _, _, hlt⟩
      have hle := htail L
      omega

/-! ## Section 4: Theorem 36.4 — Constructive Base $1 \le x < 1024$ & Full Mod-1024 Reduction -/

/-- Pure-kernel bounded-step verifier checking whether `x` reaches `1` within `fuel` `collatzShort` steps. -/
def reachesOneWithin : Nat → Nat → Bool
  | 0, x => decide (x = 1)
  | fuel + 1, x => if x == 1 then true else reachesOneWithin fuel (collatzShort x)

private theorem reachesOneWithin_sound : ∀ fuel x, reachesOneWithin fuel x = true → ReachesOne x := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    simp only [reachesOneWithin] at h
    exact ⟨0, of_decide_eq_true h⟩
  | succ fuel ih =>
    intro x h
    simp only [reachesOneWithin] at h
    by_cases hx1 : x = 1
    · subst hx1; exact ⟨0, rfl⟩
    · have hbe : (x == 1) = false := by simp [hx1]
      rw [hbe] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases ih (collatzShort x) h with ⟨n, hn⟩
      exact ⟨n + 1, hn⟩

/-- Binary-tree universal checker over `[lo, lo + 2 ^ k)` (recursion depth `k`). -/
def allPow2 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => p lo
  | k + 1, lo => allPow2 p k lo && allPow2 p k (lo + 2 ^ k)

private theorem allPow2_sound (p : Nat → Bool) :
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

/-- **Theorem 36.4 (Complete Constructive Base $1 \le x < 1024$ & Full Mod-1024 Strong-Induction Reduction —
100% Unconditional!):**
1. **Pure-Kernel Constructive Base:** Every integer `1 ≤ x < 1024` satisfies `ReachesOne x`
   (verified inside Lean 4's pure kernel via `allPow2 (fun x => x == 0 || reachesOneWithin 120 x) 10 0 = true`!),
2. **Complete Constructive Mod-1024 Strong-Induction Reduction:**
   If every `x ≥ 1024` in the **64 surviving classes modulo 1024** (`affineDrops 10 (x % 1024) = false`,
   just **6.25% of $\mathbb{N}$!**) admits a finite stopping time `∃ L ≥ 1, iter collatzShort L x < x`,
   then **`∀ x ≥ 1, ReachesOne x`** (the ENTIRE Collatz Conjecture)! -/
theorem theorem_36_4_complete_base_1024_and_mod1024_reduction :
    (∀ x, 1 ≤ x → x < 1024 → ReachesOne x) ∧
    ((∀ x, 1024 ≤ x → affineDrops 10 (x % 1024) = false → ∃ L, 1 ≤ L ∧ iter collatzShort L x < x) →
      ∀ x, 1 ≤ x → ReachesOne x) := by
  have hbase_cert : allPow2 (fun x => x == 0 || reachesOneWithin 120 x) 10 0 = true := by decide
  have hbase : ∀ x, 1 ≤ x → x < 1024 → ReachesOne x := by
    intro x hx1 hx1024
    have h := allPow2_sound (fun x => x == 0 || reachesOneWithin 120 x) 10 0 hbase_cert x (by omega) (by omega)
    have hx0 : (x == 0) = false := by simp [show x ≠ 0 by omega]
    rw [hx0, Bool.false_or] at h
    exact reachesOneWithin_sound 120 x h
  refine ⟨hbase, ?_⟩
  intro hsurv
  exact (theorem_36_1_affine_stopping_sieve_sound_and_reduction).2.2 10 hbase hsurv

end CollatzResearch
