import CollatzResearch.Basic
import CollatzResearch.Doc17SternBrocotChristoffel
import CollatzResearch.Doc22IntervalExchangeAndLocalizedChristoffel
import CollatzResearch.Doc23SymbolicComplexityAndGlobalDelocalization

/-!
# Document 25: Global Bivariate Exponential Diophantine Equations, Universal `(p, q)`-Stern–Brocot Determinants, Complete Even-Exponent Catalan–Pillai Solutions & Universal `(p, q)`-Collision Laws

This module transcends the `(2, 3)` Collatz system to create, analyze, and **100% unconditionally
solve** (ZERO Baker/LMN, ZERO Barina, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms,
ZERO Mathlib) **five global Diophantine equation families** over arbitrary integers `(X, Y) ∈ ℤ²`
and arbitrary coprime bases `(p, q)`:

1. **Theorem 25.1 (Exact Bivariate Stern–Brocot Tree & Universal Rotated Determinant Identities):**
   For EVERY `(X, Y) ∈ ℤ²` and EVERY Stern–Brocot pair `IsSternBrocotPair u v` (`w = u ++ v`):
   - **Tree Determinant:** `wordBXY X Y u * wordDXY X Y v - wordBXY X Y v * wordDXY X Y u = (X - 1) * X^(S_v - 1) * Y^(K_u - 1)`.
   - **Universal 1-Step Rotation Law:** `Y * rotChrBXY X Y K S t + (X^S - Y^K) = X^(chrExp K S t) * rotChrBXY X Y K S (t + 1)`.
   - **Universal Rotated Determinants (ALL `0 ≤ t < K`, BOTH parents `u` & `v`!):**
     - `rotChrBXY X Y K S t * wordDXY X Y u - rotChrBXY X Y Ku Su (t % Ku) * wordDXY X Y (u ++ v) = -((X - 1) * X^(S - 1 - (t*S)/K) * Y^(Ku - 1 + t))`,
     - `rotChrBXY X Y K S t * wordDXY X Y v - rotChrBXY X Y Kv Sv ((t + Ku*Kv - Ku) % Kv) * wordDXY X Y (u ++ v) = (X - 1) * X^(S + Sv - 1 - (t*S)/K) * Y^(t - 1)`.

2. **Theorem 25.2 (Universal `(p, q)`-Christoffel Divisibility Theorem & Complete Global Solution for ALL `q ≡ 1 (mod 4)`):**
   - For EVERY coprime `p, q ≥ 2`, EVERY coprime `(K, S)` with `2 ≤ K < S`, and EVERY rotation `t`:
     `Nat.gcd (rotChrBXY p q K S t).natAbs (p^S - q^K).natAbs ∣ (p - 1)`!
   - For `p = 2` and EVERY odd `q ≥ 3` (`3n+1, 5n+1, 7n+1, 9n+1, ...`):
     `Nat.Coprime (rotChrBXY 2 q K S t).natAbs (2^S - q^K).natAbs`!
   - **COMPLETE GLOBAL SOLUTION FOR ALL `q ≡ 1 (mod 4)` (`q = 5, 9, 13, 17, ...`):**
     For EVERY `q ≡ 1 (mod 4)`, EVERY coprime `2 ≤ K < S` with `q^K < 2^S`, and EVERY rotation `t`:
     **`¬ ((2 ^ S - q ^ K : Int) ∣ rotChrBXY 2 q K S t)` — ZERO SOLUTIONS!**

3. **Theorem 25.3 (Complete Global Solutions of the Even-Exponent Catalan–Pillai Equations):**
   - **(a) `2 ^ S + 1 = q ^ (2 * m)` (`q ≥ 2, m ≥ 1`) `↔ q = 3 ∧ m = 1 ∧ S = 3`** (UNIQUE solution!).
   - **(b) `2 ^ S - 1 = q ^ (2 * m)` (`q ≥ 2, m ≥ 1`)** has **ZERO solutions**!
   - **(c) `2 ^ S = q ^ K + 1` (`q % 4 = 1, S ≥ 2`)** has **ZERO solutions**!
   - **(d) Complete Solution of the Negative Even-Step `(2, q)`-Christoffel Equation:**
     For EVERY odd `q ≥ 3`, EVERY even `K = 2 * m` (`m ≥ 1`), EVERY `S > K` with `Nat.Coprime K S`
     and `2 ^ S < q ^ K`, and EVERY rotation `t`:
     `((q ^ K - 2 ^ S : Int) ∣ rotChrBXY 2 q K S t) → q = 3 ∧ K = 2 ∧ S = 3`!

4. **Theorem 25.4 (Universal `(p, q)`-adic `W`-Window Perturbation Non-Vanishing Law):**
   For EVERY coprime `p, q ≥ 2` and EVERY non-empty contiguous window perturbation `a'` of
   `chrPositions K S` on `[rMin, rMax]` with `a'[rMin] ≠ c[rMin]`, the factored quotient
   `Ω_{p, q} = (sumPosBXY p q a' - sumPosBXY p q (chrPositions K S)) / (p^e * q^(K - 1 - rMax))`
   satisfies **`¬ ((p : Int) ∣ Ω_{p, q})`** (hence strictly nonzero `Ω_{p, q} ≠ 0`!).

5. **Theorem 25.5 (Universal `(p, q)`-Affine Collision Identity & Generalized Height-Slice Law):**
   For EVERY coprime `2 ≤ p < q` and EVERY generalized `(p, q)`-affine step function `T`:
   - Exact collision law: `p ^ L * (iter T L b - iter T L a) = q ^ R * (b - a)`, forcing
     `p ^ L ≤ b - a` and `q ^ R ≤ iter T L b - iter T L a` whenever `a < b`!
   - Exact universal growth/decay laws: `p ^ L * (iter T L x + (q - 1)) ≤ q ^ L * (x + (q - 1))` and
     `x ≤ p ^ d * iter T d x`!
   - Universal `(p, q)`-height-slice excursion law yielding the critical complexity slope
     `α_*(p, q) = ln q / ln(q / p)` (which grows like `p * ln p → ∞` as `q = p + 1`)!
-/

namespace CollatzResearch

/-! ## Section 1: Bivariate `(X, Y)` Cycle Polynomials & Exact Stern–Brocot Tree Determinants -/

/-- Exact bivariate cycle numerator `B_w(X, Y)` for any parity word `w : List Bool` and `(X, Y) ∈ ℤ²`. -/
def wordBXY (X Y : Int) : List Bool → Int
  | [] => 0
  | true :: rest => Y ^ wordK rest + X * wordBXY X Y rest
  | false :: rest => X * wordBXY X Y rest

/-- Exact bivariate cycle denominator `D_w(X, Y) = X ^ (wordS w) - Y ^ (wordK w)`. -/
def wordDXY (X Y : Int) (w : List Bool) : Int :=
  X ^ wordS w - Y ^ wordK w

/-- Exact bivariate cycle numerator from an odd-step position list `[a_0, ..., a_{K-1}]`. -/
def sumPosBXY (X Y : Int) : List Nat → Int
  | [] => 0
  | a :: rest => Y ^ rest.length * X ^ a + sumPosBXY X Y rest

/-- Exact bivariate numerator of the `t`-th cyclic rotation of the `(K, S)` floor Christoffel word. -/
def rotChrBXY (X Y : Int) (K S t : Nat) : Int :=
  sumPosBXY X Y (rotChrPos K S t)

theorem wordBXY_append (X Y : Int) (u v : List Bool) :
    wordBXY X Y (u ++ v) = Y ^ wordK v * wordBXY X Y u + X ^ wordS u * wordBXY X Y v := by
  induction u with
  | nil => simp [wordBXY, wordS]
  | cons b u ih =>
    cases b
    · simp only [List.cons_append, wordBXY, wordS, List.length_cons, ih]
      rw [Int.mul_add, Int.pow_succ]
      have h1 : X * (Y ^ wordK v * wordBXY X Y u) = Y ^ wordK v * (X * wordBXY X Y u) := by ac_rfl
      have h2 : X * (X ^ u.length * wordBXY X Y v) = X ^ u.length * X * wordBXY X Y v := by ac_rfl
      rw [h1, h2]
    · simp only [List.cons_append, wordBXY, wordK_append, wordS, List.length_cons, ih]
      rw [Int.pow_add, Int.mul_add, Int.mul_add, Int.pow_succ]
      have h1 : Y ^ wordK u * Y ^ wordK v = Y ^ wordK v * Y ^ wordK u := Int.mul_comm _ _
      have h2 : X * (Y ^ wordK v * wordBXY X Y u) = Y ^ wordK v * (X * wordBXY X Y u) := by ac_rfl
      have h3 : X * (X ^ u.length * wordBXY X Y v) = X ^ u.length * X * wordBXY X Y v := by ac_rfl
      rw [h1, h2, h3, Int.add_assoc]

theorem wordDXY_append (X Y : Int) (u v : List Bool) :
    wordDXY X Y (u ++ v) = Y ^ wordK v * wordDXY X Y u + X ^ wordS u * wordDXY X Y v := by
  unfold wordDXY
  rw [wordS_append, wordK_append, Int.pow_add, Int.pow_add, Int.mul_sub, Int.mul_sub]
  have hc : Y ^ wordK v * X ^ wordS u = X ^ wordS u * Y ^ wordK v := Int.mul_comm _ _
  have hc2 : Y ^ wordK v * Y ^ wordK u = Y ^ wordK u * Y ^ wordK v := Int.mul_comm _ _
  omega

private theorem sumPosBXY_append (X Y : Int) (l1 l2 : List Nat) :
    sumPosBXY X Y (l1 ++ l2) = Y ^ l2.length * sumPosBXY X Y l1 + sumPosBXY X Y l2 := by
  induction l1 with
  | nil => simp [sumPosBXY]
  | cons a l1 ih =>
    simp only [List.cons_append, sumPosBXY, List.length_append, ih, Int.pow_add, Int.mul_add]
    have hc : Y ^ l1.length * Y ^ l2.length * X ^ a = Y ^ l2.length * (Y ^ l1.length * X ^ a) := by ac_rfl
    rw [hc, Int.add_assoc]

private theorem sumPosBXY_map_add_right (X Y : Int) (c : Nat) (l : List Nat) :
    sumPosBXY X Y (l.map (· + c)) = X ^ c * sumPosBXY X Y l := by
  induction l with
  | nil => simp [sumPosBXY]
  | cons a l ih =>
    simp only [List.map_cons, sumPosBXY, List.length_map, ih, Int.pow_add, Int.mul_add]
    have hc : Y ^ l.length * (X ^ a * X ^ c) = X ^ c * (Y ^ l.length * X ^ a) := by ac_rfl
    rw [hc]

private theorem sumPosBXY_map_add_left (X Y : Int) (c : Nat) (l : List Nat) :
    sumPosBXY X Y (l.map (fun x => c + x)) = X ^ c * sumPosBXY X Y l := by
  have hcomm : l.map (fun x => c + x) = l.map (· + c) := by
    apply List.map_congr_left; intro x _; exact Nat.add_comm c x
  rw [hcomm, sumPosBXY_map_add_right]

theorem wordBXY_eq_sumPosBXY_onesPos (X Y : Int) (w : List Bool) :
    wordBXY X Y w = sumPosBXY X Y (onesPos w) := by
  have haux : ∀ (w : List Bool) (base : Nat),
      sumPosBXY X Y (onesPosFrom base w) = X ^ base * wordBXY X Y w := by
    intro w
    induction w with
    | nil => intro base; simp [onesPosFrom, sumPosBXY, wordBXY]
    | cons b w ih =>
      intro base
      cases b
      · simp only [onesPosFrom, wordBXY]
        rw [ih (base + 1), Int.pow_succ]; ac_rfl
      · simp only [onesPosFrom, sumPosBXY, wordBXY]
        have hlen : (onesPosFrom (base + 1) w).length = wordK w := by
          have h1 : ∀ (l : List Bool) (b : Nat), (onesPosFrom b l).length = wordK l := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons c l ihl =>
              intro b; cases c
              · simp [onesPosFrom, wordK, ihl]
              · simp [onesPosFrom, wordK, ihl]
          exact h1 w (base + 1)
        rw [hlen, ih (base + 1), Int.pow_succ, Int.mul_add]
        have hc1 : Y ^ wordK w * X ^ base = X ^ base * Y ^ wordK w := Int.mul_comm _ _
        have hc2 : X ^ base * X * wordBXY X Y w = X ^ base * (X * wordBXY X Y w) := by ac_rfl
        rw [hc1, hc2]
  have h0 := haux w 0
  simp only [Int.pow_zero, Int.one_mul] at h0
  exact h0.symm

/-- **Theorem 25.1(a) (Exact Bivariate Stern–Brocot Tree Determinant — 100% Unconditional,
ALL `X, Y ∈ ℤ`, ALL Stern–Brocot Pairs):**
`wordBXY X Y u * wordDXY X Y v - wordBXY X Y v * wordDXY X Y u = (X - 1) * X^(wordS v - 1) * Y^(wordK u - 1)`! -/
theorem theorem_25_1_bivariate_sb_exact_det (X Y : Int) {u v : List Bool} (h : IsSternBrocotPair u v) :
    wordBXY X Y u * wordDXY X Y v - wordBXY X Y v * wordDXY X Y u =
      (X - 1) * X ^ (wordS v - 1) * Y ^ (wordK u - 1) := by
  induction h with
  | root =>
    simp [wordBXY, wordDXY, wordS, wordK, Int.pow_one]
  | @left u v hp ih =>
    rcases theorem_22_2_stern_brocot_exact_det hp with ⟨hKu, hSu, hSv, _, _⟩
    rw [wordBXY_append, wordDXY_append, wordS_append]
    have hcalc : wordBXY X Y u * (Y ^ wordK v * wordDXY X Y u + X ^ wordS u * wordDXY X Y v) -
        (Y ^ wordK v * wordBXY X Y u + X ^ wordS u * wordBXY X Y v) * wordDXY X Y u =
        X ^ wordS u * (wordBXY X Y u * wordDXY X Y v - wordBXY X Y v * wordDXY X Y u) := by
      rw [Int.mul_add, Int.add_mul, Int.mul_sub]
      have hc1 : wordBXY X Y u * (Y ^ wordK v * wordDXY X Y u) = Y ^ wordK v * wordBXY X Y u * wordDXY X Y u := by ac_rfl
      have hc2 : wordBXY X Y u * (X ^ wordS u * wordDXY X Y v) = X ^ wordS u * (wordBXY X Y u * wordDXY X Y v) := by ac_rfl
      have hc3 : X ^ wordS u * wordBXY X Y v * wordDXY X Y u = X ^ wordS u * (wordBXY X Y v * wordDXY X Y u) := by ac_rfl
      rw [hc1, hc2, hc3]; omega
    rw [hcalc, ih]
    have hexp : wordS u + wordS v - 1 = wordS u + (wordS v - 1) := by omega
    rw [hexp, Int.pow_add]; ac_rfl
  | @right u v hp ih =>
    rcases theorem_22_2_stern_brocot_exact_det hp with ⟨hKu, hSu, hSv, _, _⟩
    rw [wordBXY_append, wordDXY_append, wordK_append]
    have hcalc : (Y ^ wordK v * wordBXY X Y u + X ^ wordS u * wordBXY X Y v) * wordDXY X Y v -
        wordBXY X Y v * (Y ^ wordK v * wordDXY X Y u + X ^ wordS u * wordDXY X Y v) =
        Y ^ wordK v * (wordBXY X Y u * wordDXY X Y v - wordBXY X Y v * wordDXY X Y u) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_sub]
      have hc1 : Y ^ wordK v * wordBXY X Y u * wordDXY X Y v = Y ^ wordK v * (wordBXY X Y u * wordDXY X Y v) := by ac_rfl
      have hc2 : X ^ wordS u * wordBXY X Y v * wordDXY X Y v = wordBXY X Y v * (X ^ wordS u * wordDXY X Y v) := by ac_rfl
      have hc3 : wordBXY X Y v * (Y ^ wordK v * wordDXY X Y u) = Y ^ wordK v * (wordBXY X Y v * wordDXY X Y u) := by ac_rfl
      rw [hc1, hc2, hc3]; omega
    rw [hcalc, ih]
    have hexp : wordK u + wordK v - 1 = wordK v + (wordK u - 1) := by omega
    rw [hexp, Int.pow_add]; ac_rfl

/-- **Theorem 25.1(b) (Universal Bivariate 1-Step Rotation Law — 100% Unconditional, ALL `X, Y ∈ ℤ`):**
`Y * rotChrBXY X Y K S t + (X ^ S - Y ^ K) = X ^ (chrExp K S t) * rotChrBXY X Y K S (t + 1)`. -/
theorem theorem_25_1_rotChrBXY_one_step (X Y : Int) {K S : Nat} (hK : 1 ≤ K) (t : Nat) :
    Y * rotChrBXY X Y K S t + (X ^ S - Y ^ K) =
      X ^ (chrExp K S t) * rotChrBXY X Y K S (t + 1) := by
  cases K with
  | zero => omega
  | succ k =>
    have hKpos : 0 < k + 1 := by omega
    let tail : List Nat :=
      (List.range k).map (fun i => ((t + 1 + i) * S) / (k + 1) - ((t + 1) * S) / (k + 1))
    have htail_len : tail.length = k := by simp [tail]
    have hmono_t : (t * S) / (k + 1) ≤ ((t + 1) * S) / (k + 1) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right S (by omega))
    have hpos_t : rotChrPos (k + 1) S t = 0 :: tail.map (· + chrExp (k + 1) S t) := by
      unfold rotChrPos
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, Nat.sub_self, List.cons.injEq, true_and]
      simp only [tail, List.map_map]
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp_def, chrExp]
      have harg : t + (i + 1) = t + 1 + i := by omega
      have hmono_i : ((t + 1) * S) / (k + 1) ≤ ((t + 1 + i) * S) / (k + 1) :=
        Nat.div_le_div_right (Nat.mul_le_mul_right S (by omega))
      rw [harg]; omega
    have hpos_t1 : rotChrPos (k + 1) S (t + 1) =
        tail ++ [((t + 1 + k) * S) / (k + 1) - ((t + 1) * S) / (k + 1)] := by
      unfold rotChrPos
      rw [List.range_succ, List.map_append]; rfl
    have hBt : rotChrBXY X Y (k + 1) S t =
        Y ^ k + X ^ (chrExp (k + 1) S t) * sumPosBXY X Y tail := by
      unfold rotChrBXY
      rw [hpos_t, sumPosBXY, List.length_map, htail_len, Int.pow_zero, Int.mul_one, sumPosBXY_map_add_right]
    have hBt1 : rotChrBXY X Y (k + 1) S (t + 1) =
        Y * sumPosBXY X Y tail + X ^ (((t + 1 + k) * S) / (k + 1) - ((t + 1) * S) / (k + 1)) := by
      unfold rotChrBXY
      rw [hpos_t1, sumPosBXY_append]
      simp [sumPosBXY, Int.pow_one]
    have hexp_sum : chrExp (k + 1) S t +
        (((t + 1 + k) * S) / (k + 1) - ((t + 1) * S) / (k + 1)) = S := by
      unfold chrExp
      have htop : ((t + 1 + k) * S) / (k + 1) = (t * S) / (k + 1) + S := by
        have h1 : (t + 1 + k) * S = t * S + S * (k + 1) := by
          have : t + 1 + k = t + (k + 1) := by omega
          rw [this, Nat.add_mul, Nat.mul_comm (k + 1) S]
        rw [h1, Nat.add_mul_div_right _ _ hKpos]
      have hmid : ((t + 1) * S) / (k + 1) ≤ ((t + 1 + k) * S) / (k + 1) :=
        Nat.div_le_div_right (Nat.mul_le_mul_right S (by omega))
      omega
    rw [hBt, hBt1, Int.mul_add, Int.mul_add, ← Int.pow_add, hexp_sum]
    have hYk : Y * Y ^ k = Y ^ (k + 1) := by rw [Int.pow_succ, Int.mul_comm]
    have hYX : Y * (X ^ chrExp (k + 1) S t * sumPosBXY X Y tail) =
        X ^ chrExp (k + 1) S t * (Y * sumPosBXY X Y tail) := by ac_rfl
    rw [hYk, hYX]; omega

theorem rotChrBXY_mod_K (X Y : Int) {K S : Nat} (hK : 1 ≤ K) (t : Nat) :
    rotChrBXY X Y K S t = rotChrBXY X Y K S (t % K) := by
  have hper : ∀ q r, rotChrPos K S (q * K + r) = rotChrPos K S r := by
    intro q r
    induction q with
    | zero => simp
    | succ q' ih =>
      have h1 : (q' + 1) * K + r = (q' * K + r) + K := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [h1, rotChrPos_add_K hK, ih]
  unfold rotChrBXY
  have hdm : t = (t / K) * K + t % K := by rw [Nat.mul_comm]; exact (Nat.div_add_mod t K).symm
  conv => lhs; rw [hdm]
  rw [hper (t / K) (t % K)]

/-- Central-word floor identities reused for arbitrary `(X, Y)`. -/
private theorem sb_central_floor_u_25 {Ku Su K S : Nat}
    (hKu : 1 ≤ Ku) (hK : 1 ≤ K) (hdet : Ku * S = K * Su + 1)
    {j : Nat} (hj : j < K) :
    (j * S) / K = (j * Su) / Ku := by
  have hKu_pos : 0 < Ku := by omega
  have hKKu_pos : 0 < K * Ku := Nat.mul_pos (by omega) hKu_pos
  have hmul : (j * S) / K = (j * S * Ku) / (K * Ku) :=
    (Nat.mul_div_mul_right (j * S) K hKu_pos).symm
  rw [hmul]
  let q := (j * Su) / Ku
  let r := (j * Su) % Ku
  have hdm : Ku * q + r = j * Su := Nat.div_add_mod (j * Su) Ku
  have hr : r < Ku := Nat.mod_lt (j * Su) hKu_pos
  have hrem_lt : K * r + j < K * Ku := by
    have h1 : K * r + K ≤ K * Ku := by
      calc K * r + K = K * (r + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ K * Ku := Nat.mul_le_mul_left K (by omega)
    omega
  have heq : j * S * Ku = (K * Ku) * q + (K * r + j) := by
    calc j * S * Ku = j * (Ku * S) := by rw [Nat.mul_assoc, Nat.mul_comm S Ku]
      _ = j * (K * Su + 1) := by rw [hdet]
      _ = K * (j * Su) + j := by
          rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm j K, Nat.mul_assoc]
      _ = K * (Ku * q + r) + j := by rw [hdm]
      _ = (K * Ku) * q + (K * r + j) := by rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [heq, Nat.mul_add_div hKKu_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]

private theorem sb_central_floor_v_25 {Ku Su Kv Sv K S : Nat}
    (hKv : 1 ≤ Kv) (hSv : 1 ≤ Sv) (hK : K = Ku + Kv) (hS : S = Su + Sv)
    (hdet : Sv * Ku = Kv * Su + 1)
    {j : Nat} (hj1 : 1 ≤ j) (hjK : j < K) :
    (j * S) / K + (Ku * Sv - Su) = ((j + Ku * Kv - Ku) * Sv) / Kv := by
  have hKv_pos : 0 < Kv := by omega
  have hK_pos : 0 < K := by omega
  have hKKv_pos : 0 < K * Kv := Nat.mul_pos hK_pos hKv_pos
  have hKdet : K * Sv = Kv * S + 1 := by
    rw [hK, hS, Nat.add_mul, Nat.mul_add, Nat.mul_comm Ku Sv, hdet, Nat.mul_comm Kv Sv]; omega
  have h1 : (j * S) / K = (j * Sv - 1) / Kv := by
    have hmul : (j * S) / K = (j * S * Kv) / (K * Kv) :=
      (Nat.mul_div_mul_right (j * S) K hKv_pos).symm
    rw [hmul]
    let q := (j * Sv - 1) / Kv
    let r := (j * Sv - 1) % Kv
    have hdm : Kv * q + r = j * Sv - 1 := Nat.div_add_mod (j * Sv - 1) Kv
    have hr : r < Kv := Nat.mod_lt (j * Sv - 1) hKv_pos
    have hjSv_pos : 1 ≤ j * Sv := Nat.mul_pos (by omega) (by omega)
    have hrem_lt : K * r + (K - j) < K * Kv := by
      have hkr : K * r + K ≤ K * Kv := by
        calc K * r + K = K * (r + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ K * Kv := Nat.mul_le_mul_left K (by omega)
      omega
    have heq : j * S * Kv = (K * Kv) * q + (K * r + (K - j)) := by
      have hstep1 : j * S * Kv + j = K * (j * Sv) := by
        calc j * S * Kv + j = j * (Kv * S + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm Kv S, Nat.mul_assoc]
          _ = j * (K * Sv) := by rw [hKdet]
          _ = K * (j * Sv) := by rw [← Nat.mul_assoc, Nat.mul_comm j K, Nat.mul_assoc]
      have hstep2 : K * (j * Sv) = (K * Kv) * q + K * r + K := by
        have hjSv : j * Sv = Kv * q + r + 1 := by omega
        rw [hjSv, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      omega
    rw [heq, Nat.mul_add_div hKKv_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  have hKuSv_ge : Su ≤ Ku * Sv := by
    have h1' : Su ≤ Kv * Su := by
      calc Su = 1 * Su := (Nat.one_mul Su).symm
        _ ≤ Kv * Su := Nat.mul_le_mul_right Su hKv
    rw [Nat.mul_comm Ku Sv, hdet]; omega
  have hKuKv_ge : Ku ≤ Ku * Kv := by
    calc Ku = Ku * 1 := (Nat.mul_one Ku).symm
      _ ≤ Ku * Kv := Nat.mul_le_mul_left Ku hKv
  have hnum : (j + Ku * Kv - Ku) * Sv = (j * Sv - 1) + (Ku * Sv - Su) * Kv := by
    have hjSv_pos : 1 ≤ j * Sv := Nat.mul_pos (by omega) (by omega)
    have ha : (j + Ku * Kv - Ku) * Sv + Ku * Sv = (j + Ku * Kv) * Sv := by
      rw [← Nat.add_mul]; congr 1; omega
    have hb : (j + Ku * Kv) * Sv = j * Sv + (Ku * Sv) * Kv := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm Kv Sv, ← Nat.mul_assoc]
    have hc : (Ku * Sv - Su) * Kv + Su * Kv = (Ku * Sv) * Kv := by
      rw [← Nat.add_mul]; congr 1; omega
    have hd : Ku * Sv = Su * Kv + 1 := by rw [Nat.mul_comm Ku Sv, hdet, Nat.mul_comm Kv Su]
    omega
  rw [h1, hnum, Nat.add_mul_div_right _ _ hKv_pos]

private theorem rotChrPos_at_Ku_eq_onesPos_vu_25 {u v : List Bool}
    (hp : IsSternBrocotPair u v) (hKv : 1 ≤ wordK v) :
    rotChrPos (wordK (u ++ v)) (wordS (u ++ v)) (wordK u) = onesPos (v ++ u) := by
  rcases theorem_22_2_stern_brocot_exact_det hp with ⟨hKu, hSu, hSv, hdet, _⟩
  rcases stern_brocot_onesPos_eq_chr hp with ⟨hu_chr, hv_chr⟩
  let Ku := wordK u; let Su := wordS u
  let Kv := wordK v; let Sv := wordS v
  let K := wordK (u ++ v); let S := wordS (u ++ v)
  change 1 ≤ Ku at hKu; change 1 ≤ Su at hSu; change 1 ≤ Sv at hSv
  change Sv * Ku = Kv * Su + 1 at hdet
  have hKeq : K = Ku + Kv := wordK_append u v
  have hSeq : S = Su + Sv := wordS_append u v
  have hKdet_u : Ku * S = K * Su + 1 := by
    rw [hKeq, hSeq, Nat.mul_add, Nat.add_mul, Nat.mul_comm Ku Sv, hdet, Nat.mul_comm Ku Su]; omega
  have hKdet_v : K * Sv = Kv * S + 1 := by
    rw [hKeq, hSeq, Nat.add_mul, Nat.mul_add, Nat.mul_comm Ku Sv, hdet, Nat.mul_comm Kv Sv]; omega
  have haKu : (Ku * S) / K = Su := by
    rw [hKdet_u, Nat.mul_add_div (by omega : 0 < K), Nat.div_eq_of_lt (by omega : 1 < K), Nat.add_zero]
  rw [onesPos_append, hu_chr, hv_chr]
  unfold rotChrPos chrPositions
  have hKcomm : K = Kv + Ku := by omega
  change (List.range K).map (fun j => ((Ku + j) * S) / K - (Ku * S) / K) = _
  rw [show List.range K = List.range (Kv + Ku) by rw [hKcomm], List.range_add, List.map_append, List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro j hj
    have hjv : j < Kv := List.mem_range.mp hj
    change ((Ku + j) * S) / K - (Ku * S) / K = (j * Sv) / Kv
    rw [haKu]
    have hKv_pos : 0 < Kv := by omega
    have hKKv_pos : 0 < K * Kv := Nat.mul_pos (by omega) hKv_pos
    have hmul : ((Ku + j) * S) / K = ((Ku + j) * S * Kv) / (K * Kv) :=
      (Nat.mul_div_mul_right ((Ku + j) * S) K hKv_pos).symm
    have hfloor : ((Ku + j) * S) / K = Su + (j * Sv) / Kv := by
      rw [hmul]
      let q := (j * Sv) / Kv
      let r := (j * Sv) % Kv
      have hdm : Kv * q + r = j * Sv := Nat.div_add_mod (j * Sv) Kv
      have hr : r < Kv := Nat.mod_lt (j * Sv) hKv_pos
      have hrem_lt : K * r + (Kv - j) < K * Kv := by
        have hkr : K * r + K ≤ K * Kv := by
          calc K * r + K = K * (r + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ K * Kv := Nat.mul_le_mul_left K (by omega)
        omega
      have heq : (Ku + j) * S * Kv = (K * Kv) * (Su + q) + (K * r + (Kv - j)) := by
        have hstep1 : (Ku + j) * S * Kv + j = K * (Su * Kv + j * Sv) + Kv := by
          have h1 : Ku * S * Kv = K * (Su * Kv) + Kv := by
            rw [hKdet_u, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          have h2 : j * S * Kv + j = K * (j * Sv) := by
            calc j * S * Kv + j = j * (Kv * S + 1) := by
                  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm Kv S, Nat.mul_assoc]
              _ = j * (K * Sv) := by rw [hKdet_v]
              _ = K * (j * Sv) := by rw [← Nat.mul_assoc, Nat.mul_comm j K, Nat.mul_assoc]
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_add]; omega
        have hstep2 : K * (Su * Kv + j * Sv) = (K * Kv) * (Su + q) + K * r := by
          rw [← hdm, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm Su Kv, Nat.mul_assoc, Nat.mul_assoc, ← Nat.add_assoc]
        omega
      rw [heq, Nat.mul_add_div hKKv_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    rw [hfloor]; exact Nat.add_sub_cancel_left Su ((j * Sv) / Kv)
  · apply List.map_congr_left
    intro i hi
    have hiu : i < Ku := List.mem_range.mp hi
    change ((Ku + (Kv + i)) * S) / K - (Ku * S) / K = Sv + (i * Su) / Ku
    rw [haKu]
    have htop : ((Ku + (Kv + i)) * S) / K = (i * S) / K + S := by
      have h1 : (Ku + (Kv + i)) * S = i * S + S * K := by
        have : Ku + (Kv + i) = i + K := by omega
        rw [this, Nat.add_mul, Nat.mul_comm K S]
      rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < K)]
    have hfl := sb_central_floor_u_25 hKu (by omega : 1 ≤ K) hKdet_u (by omega : i < K)
    rw [htop, hfl, hSeq, Nat.add_comm ((i * Su) / Ku) (Su + Sv), Nat.add_assoc]
    exact Nat.add_sub_cancel_left Su (Sv + (i * Su) / Ku)

private theorem int_pow_ne_zero {a : Int} (ha : a ≠ 0) (n : Nat) : a ^ n ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ]
    intro h0
    rcases Int.mul_eq_zero.mp h0 with h1 | h2
    · exact ih h1
    · exact ha h2

/-- **Theorem 25.1(c) (Exact Universal Bivariate Rotated Stern–Brocot Determinant Identities —
100% Unconditional, ALL `X, Y ∈ ℤ` with `X ≠ 0`, `Y ≠ 0`, ALL Rotations `0 ≤ t < K`, BOTH `u` & `v`!):** -/
theorem theorem_25_1_bivariate_rotated_sb_det
    {X Y : Int} (hX0 : X ≠ 0) (hY0 : Y ≠ 0) {u v : List Bool} (hp : IsSternBrocotPair u v) :
    (∀ t, t < wordK (u ++ v) →
      rotChrBXY X Y (wordK (u ++ v)) (wordS (u ++ v)) t * wordDXY X Y u -
        rotChrBXY X Y (wordK u) (wordS u) (t % wordK u) * wordDXY X Y (u ++ v) =
        -((X - 1) * X ^ (wordS (u ++ v) - 1 - (t * wordS (u ++ v)) / wordK (u ++ v)) *
          Y ^ (wordK u - 1 + t))) ∧
    (1 ≤ wordK v → ∀ t, 1 ≤ t → t < wordK (u ++ v) →
      rotChrBXY X Y (wordK (u ++ v)) (wordS (u ++ v)) t * wordDXY X Y v -
        rotChrBXY X Y (wordK v) (wordS v) ((t + wordK u * wordK v - wordK u) % wordK v) * wordDXY X Y (u ++ v) =
        (X - 1) * X ^ (wordS (u ++ v) + wordS v - 1 - (t * wordS (u ++ v)) / wordK (u ++ v)) *
          Y ^ (t - 1)) := by
  rcases theorem_22_2_stern_brocot_exact_det hp with ⟨hKu, hSu, hSv, hdet, _⟩
  rcases stern_brocot_onesPos_eq_chr hp with ⟨hu_chr, hv_chr⟩
  have hBD_uv := theorem_25_1_bivariate_sb_exact_det X Y hp
  have hdet_u0 : wordBXY X Y (u ++ v) * wordDXY X Y u - wordBXY X Y u * wordDXY X Y (u ++ v) =
      -((X - 1) * X ^ (wordS (u ++ v) - 1) * Y ^ (wordK u - 1)) := by
    have hl := theorem_25_1_bivariate_sb_exact_det X Y (IsSternBrocotPair.left hp)
    omega
  let Ku := wordK u; let Su := wordS u
  let Kv := wordK v; let Sv := wordS v
  let K := wordK (u ++ v); let S := wordS (u ++ v)
  change 1 ≤ Ku at hKu; change 1 ≤ Su at hSu; change 1 ≤ Sv at hSv
  change Sv * Ku = Kv * Su + 1 at hdet
  have hKeq : K = Ku + Kv := wordK_append u v
  have hSeq : S = Su + Sv := wordS_append u v
  have hK1 : 1 ≤ K := by omega
  have hS1 : 1 ≤ S := by omega
  have hKdet_u : Ku * S = K * Su + 1 := by
    rw [hKeq, hSeq, Nat.mul_add, Nat.add_mul, Nat.mul_comm Ku Sv, hdet, Nat.mul_comm Ku Su]; omega
  have ha_le : ∀ t, t < K → (t * S) / K ≤ S - 1 := by
    intro t ht
    have hlt : t * S < K * S := Nat.mul_lt_mul_of_pos_right ht (by omega)
    have hdiv_lt : (t * S) / K < S := (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr (by rw [Nat.mul_comm S K]; exact hlt)
    omega
  -- Part 1: Lower-slope parent `u`
  have hpart1 : ∀ t, t < K →
      rotChrBXY X Y K S t * wordDXY X Y u -
        rotChrBXY X Y Ku Su (t % Ku) * wordDXY X Y (u ++ v) =
        -((X - 1) * X ^ (S - 1 - (t * S) / K) * Y ^ (Ku - 1 + t)) := by
    have hraw : ∀ t, t < K →
        rotChrBXY X Y K S t * wordDXY X Y u -
          rotChrBXY X Y Ku Su t * wordDXY X Y (u ++ v) =
          -((X - 1) * X ^ (S - 1 - (t * S) / K) * Y ^ (Ku - 1 + t)) := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [Nat.zero_mul, Nat.zero_div, Nat.sub_zero, Nat.add_zero]
        have hBw0 : rotChrBXY X Y K S 0 = wordBXY X Y (u ++ v) := by
          unfold rotChrBXY; rw [rotChrPos_zero, wordBXY_eq_sumPosBXY_onesPos]
          have hchr_w := (stern_brocot_onesPos_eq_chr (IsSternBrocotPair.left hp)).2
          rw [hchr_w]
        have hBu0 : rotChrBXY X Y Ku Su 0 = wordBXY X Y u := by
          unfold rotChrBXY; rw [rotChrPos_zero, wordBXY_eq_sumPosBXY_onesPos, hu_chr]
        rw [hBw0, hBu0]; exact hdet_u0
      | succ t ih =>
        intro htK
        have hprev := ih (by omega)
        have hexp_eq : chrExp K S t = chrExp Ku Su t := by
          unfold chrExp
          rw [sb_central_floor_u_25 hKu hK1 hKdet_u (by omega : t + 1 < K),
              sb_central_floor_u_25 hKu hK1 hKdet_u (by omega : t < K)]
        let e := chrExp K S t
        have hstep_w : Y * rotChrBXY X Y K S t + wordDXY X Y (u ++ v) =
            X ^ e * rotChrBXY X Y K S (t + 1) := by
          unfold wordDXY; exact theorem_25_1_rotChrBXY_one_step X Y hK1 t
        have hstep_u : Y * rotChrBXY X Y Ku Su t + wordDXY X Y u =
            X ^ e * rotChrBXY X Y Ku Su (t + 1) := by
          unfold wordDXY; rw [show e = chrExp Ku Su t from hexp_eq]
          exact theorem_25_1_rotChrBXY_one_step X Y hKu t
        have hmul : X ^ e * (rotChrBXY X Y K S (t + 1) * wordDXY X Y u -
              rotChrBXY X Y Ku Su (t + 1) * wordDXY X Y (u ++ v)) =
            Y * (rotChrBXY X Y K S t * wordDXY X Y u -
              rotChrBXY X Y Ku Su t * wordDXY X Y (u ++ v)) := by
          rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc, ← hstep_w, ← hstep_u]
          rw [Int.add_mul, Int.add_mul, Int.mul_sub]
          have hc1 : Y * rotChrBXY X Y K S t * wordDXY X Y u = Y * (rotChrBXY X Y K S t * wordDXY X Y u) := by ac_rfl
          have hc2 : Y * rotChrBXY X Y Ku Su t * wordDXY X Y (u ++ v) = Y * (rotChrBXY X Y Ku Su t * wordDXY X Y (u ++ v)) := by ac_rfl
          have hc3 : wordDXY X Y (u ++ v) * wordDXY X Y u = wordDXY X Y u * wordDXY X Y (u ++ v) := Int.mul_comm _ _
          rw [hc1, hc2, hc3]; omega
        rw [hprev] at hmul
        have ha1 : (t * S) / K ≤ ((t + 1) * S) / K := Nat.div_le_div_right (Nat.mul_le_mul_right S (by omega))
        have ha2 : ((t + 1) * S) / K ≤ S - 1 := ha_le (t + 1) htK
        have hexp2 : S - 1 - (t * S) / K = e + (S - 1 - ((t + 1) * S) / K) := by unfold e chrExp; omega
        have hexp3 : Ku - 1 + (t + 1) = (Ku - 1 + t) + 1 := by omega
        have hrhs : Y * -((X - 1) * X ^ (S - 1 - (t * S) / K) * Y ^ (Ku - 1 + t)) =
            X ^ e * -((X - 1) * X ^ (S - 1 - ((t + 1) * S) / K) * Y ^ (Ku - 1 + (t + 1))) := by
          rw [hexp2, hexp3, Int.pow_add X, Int.pow_succ, Int.mul_neg, Int.mul_neg]
          congr 1; ac_rfl
        rw [hrhs] at hmul
        exact Int.eq_of_mul_eq_mul_left (int_pow_ne_zero hX0 e) hmul
    intro t ht
    rw [← rotChrBXY_mod_K X Y hKu t]
    exact hraw t ht
  -- Part 2: Upper-slope parent `v`
  have hpart2 : 1 ≤ Kv → ∀ t, 1 ≤ t → t < K →
      rotChrBXY X Y K S t * wordDXY X Y v -
        rotChrBXY X Y Kv Sv ((t + Ku * Kv - Ku) % Kv) * wordDXY X Y (u ++ v) =
        (X - 1) * X ^ (S + Sv - 1 - (t * S) / K) * Y ^ (t - 1) := by
    intro hKv
    let Δv : Nat → Int := fun t =>
      rotChrBXY X Y K S t * wordDXY X Y v - rotChrBXY X Y Kv Sv (t + Ku * Kv - Ku) * wordDXY X Y (u ++ v)
    let tgt : Nat → Int := fun t =>
      (X - 1) * X ^ (S + Sv - 1 - (t * S) / K) * Y ^ (t - 1)
    have hrec : ∀ t, 1 ≤ t → t + 1 < K → X ^ (chrExp K S t) * Δv (t + 1) = Y * Δv t := by
      intro t ht1 ht1K
      have hKuKv_ge : Ku ≤ Ku * Kv := by
        calc Ku = Ku * 1 := (Nat.mul_one Ku).symm
          _ ≤ Ku * Kv := Nat.mul_le_mul_left Ku hKv
      have hexp_eq : chrExp K S t = chrExp Kv Sv (t + Ku * Kv - Ku) := by
        unfold chrExp
        have hfl1 := sb_central_floor_v_25 hKv hSv hKeq hSeq hdet (by omega : 1 ≤ t + 1) ht1K
        have hfl0 := sb_central_floor_v_25 hKv hSv hKeq hSeq hdet ht1 (by omega : t < K)
        have hidx : t + 1 + Ku * Kv - Ku = t + Ku * Kv - Ku + 1 := by omega
        rw [← hidx]; omega
      let e := chrExp K S t
      have hidx : t + 1 + Ku * Kv - Ku = (t + Ku * Kv - Ku) + 1 := by omega
      have hstep_w : Y * rotChrBXY X Y K S t + wordDXY X Y (u ++ v) = X ^ e * rotChrBXY X Y K S (t + 1) := by
        unfold wordDXY; exact theorem_25_1_rotChrBXY_one_step X Y hK1 t
      have hstep_v : Y * rotChrBXY X Y Kv Sv (t + Ku * Kv - Ku) + wordDXY X Y v =
          X ^ e * rotChrBXY X Y Kv Sv (t + 1 + Ku * Kv - Ku) := by
        unfold wordDXY; rw [hidx, show e = chrExp Kv Sv (t + Ku * Kv - Ku) from hexp_eq]
        exact theorem_25_1_rotChrBXY_one_step X Y hKv (t + Ku * Kv - Ku)
      dsimp only [Δv]
      rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc, ← hstep_w, ← hstep_v]
      rw [Int.add_mul, Int.add_mul, Int.mul_sub]
      have hc1 : Y * rotChrBXY X Y K S t * wordDXY X Y v = Y * (rotChrBXY X Y K S t * wordDXY X Y v) := by ac_rfl
      have hc2 : Y * rotChrBXY X Y Kv Sv (t + Ku * Kv - Ku) * wordDXY X Y (u ++ v) =
          Y * (rotChrBXY X Y Kv Sv (t + Ku * Kv - Ku) * wordDXY X Y (u ++ v)) := by ac_rfl
      have hc3 : wordDXY X Y (u ++ v) * wordDXY X Y v = wordDXY X Y v * wordDXY X Y (u ++ v) := Int.mul_comm _ _
      rw [hc1, hc2, hc3]; omega
    have htgt_rec : ∀ t, 1 ≤ t → t + 1 < K → X ^ (chrExp K S t) * tgt (t + 1) = Y * tgt t := by
      intro t ht1 ht1K
      dsimp only [tgt]
      have ha1 : (t * S) / K ≤ ((t + 1) * S) / K := Nat.div_le_div_right (Nat.mul_le_mul_right S (by omega))
      have ha2 : ((t + 1) * S) / K ≤ S - 1 := ha_le (t + 1) ht1K
      have hexp2 : S + Sv - 1 - (t * S) / K = chrExp K S t + (S + Sv - 1 - ((t + 1) * S) / K) := by
        unfold chrExp; omega
      have hexp3 : t + 1 - 1 = (t - 1) + 1 := by omega
      rw [hexp2, hexp3, Int.pow_add X, Int.pow_succ]; ac_rfl
    have hbase_Ku : Δv Ku = tgt Ku := by
      dsimp only [Δv, tgt]
      have hKu_idx : Ku + Ku * Kv - Ku = Ku * Kv := by omega
      have hrot_v0 : rotChrBXY X Y Kv Sv (Ku * Kv) = wordBXY X Y v := by
        rw [rotChrBXY_mod_K X Y hKv, Nat.mul_mod_left]
        unfold rotChrBXY; rw [rotChrPos_zero, wordBXY_eq_sumPosBXY_onesPos, hv_chr]
      have hrot_wKu : rotChrBXY X Y K S Ku = wordBXY X Y (v ++ u) := by
        unfold rotChrBXY
        rw [rotChrPos_at_Ku_eq_onesPos_vu_25 hp hKv, ← wordBXY_eq_sumPosBXY_onesPos]
      have hD_vu : wordDXY X Y (v ++ u) = wordDXY X Y (u ++ v) := by
        unfold wordDXY; rw [wordS_append, wordS_append, wordK_append, wordK_append, Nat.add_comm Sv Su, Nat.add_comm Kv Ku]
      have haKu : (Ku * S) / K = Su := by
        rw [hKdet_u, Nat.mul_add_div (by omega : 0 < K), Nat.div_eq_of_lt (by omega : 1 < K), Nat.add_zero]
      rw [hKu_idx, hrot_v0, hrot_wKu, ← hD_vu, wordBXY_append, wordDXY_append]
      have hcalc : (Y ^ Ku * wordBXY X Y v + X ^ Sv * wordBXY X Y u) * wordDXY X Y v -
          wordBXY X Y v * (Y ^ Ku * wordDXY X Y v + X ^ Sv * wordDXY X Y u) =
          X ^ Sv * (wordBXY X Y u * wordDXY X Y v - wordBXY X Y v * wordDXY X Y u) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_sub]
        have hc1 : Y ^ Ku * wordBXY X Y v * wordDXY X Y v = wordBXY X Y v * (Y ^ Ku * wordDXY X Y v) := by ac_rfl
        have hc2 : X ^ Sv * wordBXY X Y u * wordDXY X Y v = X ^ Sv * (wordBXY X Y u * wordDXY X Y v) := by ac_rfl
        have hc3 : wordBXY X Y v * (X ^ Sv * wordDXY X Y u) = X ^ Sv * (wordBXY X Y v * wordDXY X Y u) := by ac_rfl
        rw [hc1, hc2, hc3]; omega
      rw [hcalc, hBD_uv, haKu]
      have hexp : S + Sv - 1 - Su = Sv + (Sv - 1) := by omega
      rw [hexp, Int.pow_add]; ac_rfl
    have hup : ∀ d, Ku + d < K → Δv (Ku + d) = tgt (Ku + d) := by
      intro d
      induction d with
      | zero => intro _; simpa using hbase_Ku
      | succ d ih =>
        intro hlt
        have hprev := ih (by omega)
        have h1 := hrec (Ku + d) (by omega) (by omega)
        have h2 := htgt_rec (Ku + d) (by omega) (by omega)
        have hidx : Ku + (d + 1) = Ku + d + 1 := by omega
        rw [hidx]; rw [hprev] at h1
        exact Int.eq_of_mul_eq_mul_left (int_pow_ne_zero hX0 _) (h1.trans h2.symm)
    have hdown : ∀ d, d < Ku → Δv (Ku - d) = tgt (Ku - d) := by
      intro d
      induction d with
      | zero => intro _; simpa using hbase_Ku
      | succ d ih =>
        intro hdKu
        have hprev := ih (by omega)
        have hidx : (Ku - (d + 1)) + 1 = Ku - d := by omega
        have h1 := hrec (Ku - (d + 1)) (by omega) (by omega)
        have h2 := htgt_rec (Ku - (d + 1)) (by omega) (by omega)
        rw [hidx, hprev] at h1; rw [hidx] at h2
        exact Int.eq_of_mul_eq_mul_left hY0 (h1.symm.trans h2)
    intro t ht1 htK
    rw [← rotChrBXY_mod_K X Y hKv (t + Ku * Kv - Ku)]
    by_cases hge : Ku ≤ t
    · have h1 := hup (t - Ku) (by omega)
      have h2 : Ku + (t - Ku) = t := by omega
      rw [h2] at h1; exact h1
    · have h1 := hdown (Ku - t) (by omega)
      have h2 : Ku - (Ku - t) = t := by omega
      rw [h2] at h1; exact h1
  exact ⟨hpart1, hpart2⟩

/-! ## Section 2: Theorem 25.2 — Universal `(p, q)`-Christoffel GCD Law & Complete Solution for `q ≡ 1 (mod 4)` -/

private theorem coprime_pow_diff_left {p q K S : Nat}
    (hcop : Nat.Coprime p q) (hS : 1 ≤ S) :
    Nat.Coprime ((p : Int) ^ S - (q : Int) ^ K).natAbs p := by
  have h1 : Nat.gcd ((p : Int) ^ S - (q : Int) ^ K).natAbs p ∣ p := Nat.gcd_dvd_right _ _
  have h2 : Nat.gcd ((p : Int) ^ S - (q : Int) ^ K).natAbs p ∣ ((p : Int) ^ S - (q : Int) ^ K).natAbs :=
    Nat.gcd_dvd_left _ _
  let g := Nat.gcd ((p : Int) ^ S - (q : Int) ^ K).natAbs p
  have hg_p : (g : Int) ∣ (p : Int) := Int.ofNat_dvd.mpr h1
  have hg_diff : (g : Int) ∣ (p : Int) ^ S - (q : Int) ^ K := Int.ofNat_dvd_left.mpr h2
  have hg_pS : (g : Int) ∣ (p : Int) ^ S := by
    cases S with
    | zero => omega
    | succ s' =>
      rw [Int.pow_succ]
      rcases hg_p with ⟨k, hk⟩
      exact ⟨(p : Int) ^ s' * k, by rw [hk]; ac_rfl⟩
  have hg_qK_int : (g : Int) ∣ (q : Int) ^ K := by
    rcases hg_pS with ⟨k1, hk1⟩
    rcases hg_diff with ⟨k2, hk2⟩
    exact ⟨k1 - k2, by rw [Int.mul_sub, ← hk1, ← hk2]; omega⟩
  have hg_qK : g ∣ q ^ K := Int.ofNat_dvd.mp (by simpa using hg_qK_int)
  have hcop_g_qK : Nat.Coprime g (q ^ K) :=
    (Nat.Coprime.coprime_dvd_left h1 hcop).pow_right K
  have hg_dvd_1 : g ∣ 1 := by
    have : Nat.gcd g (q ^ K) = g := Nat.gcd_eq_left hg_qK
    rw [hcop_g_qK] at this; exact this ▸ Nat.dvd_refl 1
  exact Nat.eq_one_of_dvd_one hg_dvd_1

private theorem coprime_pow_diff_right {p q K S : Nat}
    (hcop : Nat.Coprime p q) (hK : 1 ≤ K) :
    Nat.Coprime ((p : Int) ^ S - (q : Int) ^ K).natAbs q := by
  have h1 : ((p : Int) ^ S - (q : Int) ^ K).natAbs = ((q : Int) ^ K - (p : Int) ^ S).natAbs := by
    rw [← Int.natAbs_neg]; congr 1; omega
  rw [h1]
  exact coprime_pow_diff_left hcop.symm hK

/-- **Theorem 25.2(a) (Universal `(p, q)`-Christoffel GCD Theorem — 100% Unconditional,
ALL Coprime `p, q ≥ 2`, ALL Coprime `2 ≤ K < S`, ALL Rotations `t`!):**
`Nat.gcd (rotChrBXY p q K S t).natAbs ((p : Int)^S - (q : Int)^K).natAbs ∣ (p - 1)`! -/
theorem theorem_25_2_universal_pq_christoffel_gcd
    {p q K S : Nat} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hcop_pq : Nat.Coprime p q)
    (hK2 : 2 ≤ K) (hKS : K < S) (hcop_KS : Nat.Coprime K S) (t : Nat) :
    Nat.gcd (rotChrBXY p q K S t).natAbs ((p : Int) ^ S - (q : Int) ^ K).natAbs ∣ (p - 1) := by
  have hK1 : 1 ≤ K := by omega
  rw [rotChrBXY_mod_K p q hK1 t]
  rcases stern_brocot_parents_of_coprime hK2 hKS hcop_KS with
    ⟨u, v, hsb, hKw, hSw, _, _, _, _, _, _⟩
  have hp0 : (p : Int) ≠ 0 := by omega
  have hq0 : (q : Int) ≠ 0 := by omega
  have hdet := (theorem_25_1_bivariate_rotated_sb_det hp0 hq0 hsb).1 (t % K)
    (by rw [hKw]; exact Nat.mod_lt t (by omega))
  rw [hKw, hSw] at hdet
  let B := rotChrBXY p q K S (t % K)
  let D : Int := (p : Int) ^ S - (q : Int) ^ K
  let g := Nat.gcd B.natAbs D.natAbs
  have hgB : (g : Int) ∣ B := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hgD : (g : Int) ∣ D := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have hDw : wordDXY p q (u ++ v) = D := by unfold wordDXY; rw [hKw, hSw]
  rw [hDw] at hdet
  let a := S - 1 - ((t % K) * S) / K
  let b := wordK u - 1 + t % K
  have hg_dvd_prod : g ∣ (p - 1) * (p ^ a * q ^ b) := by
    rcases hgB with ⟨kB, hkB⟩
    rcases hgD with ⟨kD, hkD⟩
    have hmul : (g : Int) * (kB * wordDXY p q u - rotChrBXY p q (wordK u) (wordS u) (t % K % wordK u) * kD) =
        -((((p - 1) * (p ^ a * q ^ b) : Nat) : Int)) := by
      have h1 : B = (g : Int) * kB := hkB
      have h2 : D = (g : Int) * kD := hkD
      change B * wordDXY p q u - rotChrBXY p q (wordK u) (wordS u) (t % K % wordK u) * D = _ at hdet
      rw [h1, h2] at hdet
      have hfac : (g : Int) * kB * wordDXY p q u -
          rotChrBXY p q (wordK u) (wordS u) (t % K % wordK u) * ((g : Int) * kD) =
          (g : Int) * (kB * wordDXY p q u - rotChrBXY p q (wordK u) (wordS u) (t % K % wordK u) * kD) := by
        rw [Int.mul_sub, Int.mul_assoc]; congr 1; ac_rfl
      rw [← hfac, hdet]
      have hp1 : (((p - 1 : Nat) : Int)) = (p : Int) - 1 := by omega
      dsimp only [a, b]; push_cast; rw [hp1]; ac_rfl
    have hint_dvd : (g : Int) ∣ ((((p - 1) * (p ^ a * q ^ b) : Nat) : Int)) :=
      ⟨-(kB * wordDXY p q u - rotChrBXY p q (wordK u) (wordS u) (t % K % wordK u) * kD), by
        rw [Int.mul_neg, hmul, Int.neg_neg]⟩
    exact Int.ofNat_dvd.mp hint_dvd
  have hg_cop_p : Nat.Coprime g p :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) (coprime_pow_diff_left hcop_pq (by omega))
  have hg_cop_q : Nat.Coprime g q :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) (coprime_pow_diff_right hcop_pq hK1)
  have hg_cop_pq : Nat.Coprime g (p ^ a * q ^ b) :=
    (hg_cop_p.pow_right a).mul_right (hg_cop_q.pow_right b)
  exact hg_cop_pq.dvd_of_dvd_mul_right hg_dvd_prod

/-- **Theorem 25.2(b) (Universal `p = 2` Christoffel Coprimality for ALL Odd `q ≥ 3` — 100% Unconditional):**
Covers `3n + 1, 5n + 1, 7n + 1, 9n + 1, 11n + 1, ...` simultaneously! -/
theorem theorem_25_2_universal_two_q_christoffel_coprime
    {q K S : Nat} (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hK2 : 2 ≤ K) (hKS : K < S) (hcop_KS : Nat.Coprime K S) (t : Nat) :
    Nat.Coprime (rotChrBXY 2 q K S t).natAbs ((2 : Int) ^ S - (q : Int) ^ K).natAbs := by
  have hcop_2q : Nat.Coprime 2 q := by
    have hle : Nat.gcd 2 q ≤ 2 := Nat.gcd_le_left q (by decide)
    have hpos : 0 < Nat.gcd 2 q := Nat.gcd_pos_of_pos_left q (by decide)
    have hd2 : Nat.gcd 2 q ∣ 2 := Nat.gcd_dvd_left 2 q
    have hdq : Nat.gcd 2 q ∣ q := Nat.gcd_dvd_right 2 q
    by_cases h1 : Nat.gcd 2 q = 1
    · exact h1
    · have h2 : Nat.gcd 2 q = 2 := by omega
      rw [h2] at hdq; omega
  have hdvd1 := theorem_25_2_universal_pq_christoffel_gcd (by decide : 2 ≤ 2) (by omega) hcop_2q hK2 hKS hcop_KS t
  exact Nat.eq_one_of_dvd_one hdvd1

/-- **Theorem 25.2(c) (COMPLETE GLOBAL SOLUTION for ALL `q ≡ 1 (mod 4)` — ZERO SOLUTIONS!):**
For EVERY `q ≡ 1 (mod 4)` (`q = 5, 9, 13, 17, 21, ...`), EVERY coprime `(K, S)` with `2 ≤ K < S`
and `q ^ K < 2 ^ S`, and EVERY cyclic rotation `t`, `(2 ^ S - q ^ K)` NEVER divides `rotChrBXY 2 q K S t`! -/
theorem theorem_25_2_no_positive_christoffel_cycle_q_mod4_eq_1
    {q K S : Nat} (hq5 : 5 ≤ q) (hq4 : q % 4 = 1)
    (hK2 : 2 ≤ K) (hKS : K < S) (hcop_KS : Nat.Coprime K S) (hpos : q ^ K < 2 ^ S) (t : Nat) :
    ¬ (((2 : Int) ^ S - (q : Int) ^ K) ∣ rotChrBXY 2 q K S t) := by
  intro hdvd
  have hcop := @theorem_25_2_universal_two_q_christoffel_coprime q K S (by omega) (by omega) hK2 hKS hcop_KS t
  have hnat_dvd : ((2 : Int) ^ S - (q : Int) ^ K).natAbs ∣ (rotChrBXY 2 q K S t).natAbs :=
    Int.natAbs_dvd_natAbs.mpr hdvd
  have hD_eq1 : ((2 : Int) ^ S - (q : Int) ^ K).natAbs = 1 := by
    have h1 : Nat.gcd (rotChrBXY 2 q K S t).natAbs ((2 : Int) ^ S - (q : Int) ^ K).natAbs =
        ((2 : Int) ^ S - (q : Int) ^ K).natAbs := Nat.gcd_eq_right hnat_dvd
    rw [hcop] at h1; exact h1.symm
  have hD_nat : 2 ^ S - q ^ K = 1 := by
    have h2 : ((2 : Int) ^ S - (q : Int) ^ K) = ((2 ^ S - q ^ K : Nat) : Int) := by
      rw [Int.ofNat_sub (Nat.le_of_lt hpos)]; push_cast; rfl
    rw [h2, Int.natAbs_natCast] at hD_eq1; exact hD_eq1
  -- Mod 4 contradiction: `2 ^ S % 4 = 0` (since `S ≥ 3`), while `q ^ K % 4 = 1`!
  have h2S4 : 2 ^ S % 4 = 0 := by
    have hS2 : 2 ≤ S := by omega
    have h1 : 2 ^ S = 4 * 2 ^ (S - 2) := by
      have : S = 2 + (S - 2) := by omega
      conv => lhs; rw [this, Nat.pow_add]
    omega
  have hqK4 : q ^ K % 4 = 1 := by
    have haux : ∀ n, q ^ n % 4 = 1 := by
      intro n; induction n with
      | zero => simp
      | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hq4]
    exact haux K
  omega

/-! ## Section 3: Theorem 25.3 — Complete Global Solutions of Even-Exponent Catalan–Pillai Equations -/

/-- Helper: every divisor of `2 ^ S` is `2 ^ a` for some `a ≤ S`! -/
private theorem dvd_two_pow_eq_two_pow {d S : Nat} (hd : d ∣ 2 ^ S) :
    ∃ a, a ≤ S ∧ d = 2 ^ a := by
  induction S generalizing d with
  | zero =>
    have h1 : d = 1 := Nat.eq_one_of_dvd_one hd
    exact ⟨0, Nat.le_refl 0, h1⟩
  | succ s ih =>
    by_cases h1 : d = 1
    · exact ⟨0, Nat.zero_le _, h1⟩
    · have h2d : 2 ∣ d := by
        by_cases hodd : d % 2 = 1
        · exfalso
          have hcop : Nat.Coprime d 2 := by
            have hle : Nat.gcd d 2 ≤ 2 := Nat.gcd_le_right d (by decide)
            have hpos : 0 < Nat.gcd d 2 := Nat.gcd_pos_of_pos_right d (by decide)
            have hd2 : Nat.gcd d 2 ∣ 2 := Nat.gcd_dvd_right d 2
            have hdd : Nat.gcd d 2 ∣ d := Nat.gcd_dvd_left d 2
            by_cases hg1 : Nat.gcd d 2 = 1
            · exact hg1
            · have hg2 : Nat.gcd d 2 = 2 := by omega
              rw [hg2] at hdd; omega
          have hcopS : Nat.Coprime d (2 ^ (s + 1)) := hcop.pow_right (s + 1)
          have hgd : d = 1 := by
            have := Nat.gcd_eq_left hd; rw [hcopS] at this; exact this.symm
          exact h1 hgd
        · omega
      rcases h2d with ⟨d', rfl⟩
      have hd' : d' ∣ 2 ^ s := by
        rcases hd with ⟨k, hk⟩
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, Nat.mul_assoc] at hk
        exact ⟨k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hk⟩
      rcases ih hd' with ⟨a, ha, rfl⟩
      exact ⟨a + 1, by omega, by rw [Nat.pow_succ, Nat.mul_comm]⟩

/-- **Theorem 25.3(a) (Complete Global Solution of `2 ^ S + 1 = q ^ (2 * m)` — 100% Unconditional!):**
For ALL `q ≥ 2`, `m ≥ 1`, `S : Nat`:
  **`2 ^ S + 1 = q ^ (2 * m) ↔ q = 3 ∧ m = 1 ∧ S = 3`**! -/
theorem theorem_25_3_catalan_even_plus_one {q m S : Nat} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    2 ^ S + 1 = q ^ (2 * m) ↔ q = 3 ∧ m = 1 ∧ S = 3 := by
  constructor
  · intro heq
    let x := q ^ m
    have hx2 : 2 ≤ x := by
      calc 2 ≤ q := hq
        _ = q ^ 1 := (Nat.pow_one q).symm
        _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
    have hsq : x * x = 2 ^ S + 1 := by
      dsimp only [x]; rw [← Nat.pow_add, show m + m = 2 * m by omega]; exact heq.symm
    have hfac : (x - 1) * (x + 1) = 2 ^ S := by
      have h1 : (x - 1) * (x + 1) + 1 = x * x := by
        rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
        have hxle : x ≤ x * x := Nat.le_mul_self x
        omega
      omega
    rcases dvd_two_pow_eq_two_pow ⟨x + 1, hfac.symm⟩ with ⟨a, _, ha⟩
    rcases dvd_two_pow_eq_two_pow ⟨x - 1, by rw [Nat.mul_comm]; exact hfac.symm⟩ with ⟨b, _, hb⟩
    -- `2 ^ b - 2 ^ a = 2` uniquely forces `a = 1, b = 2`!
    have hdiff : 2 ^ b = 2 ^ a + 2 := by omega
    have ha1 : a = 1 := by
      cases a with
      | zero =>
        simp only [Nat.pow_zero] at hdiff
        -- `2 ^ b = 3`, impossible!
        cases b with
        | zero => simp at hdiff
        | succ b' => rw [Nat.pow_succ] at hdiff; omega
      | succ a' =>
        cases a' with
        | zero => rfl
        | succ a'' =>
          -- `4 ∣ 2 ^ (a'' + 2)`, so `2 ^ b % 4 = 2`, forcing `b = 1`, contradicting `2 ^ b > 2 ^ (a'' + 2) ≥ 4`!
          have h4a : 4 ≤ 2 ^ (a'' + 2) := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ (a'' + 2) := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
          have h2b4 : 2 ^ b % 4 = 0 := by
            have hb2 : 2 ≤ b := by
              by_cases hlt : b < 2
              · have : 2 ^ b ≤ 2 := by
                  cases b with | zero => decide | succ b' => cases b' with | zero => decide | succ _ => omega
                omega
              · omega
            have : 2 ^ b = 4 * 2 ^ (b - 2) := by
              have hb' : b = 2 + (b - 2) := by omega
              conv => lhs; rw [hb', Nat.pow_add]
            omega
          have h2a4 : 2 ^ (a'' + 2) % 4 = 0 := by
            have : 2 ^ (a'' + 2) = 4 * 2 ^ a'' := by rw [Nat.add_comm, Nat.pow_add]
            omega
          omega
    have hx3 : x = 3 := by rw [ha1] at ha; omega
    have hq3 : q = 3 := by
      by_cases hm1 : m = 1
      · subst hm1; simpa [x] using hx3
      · exfalso
        have hm2 : 2 ≤ m := by omega
        have h4 : 4 ≤ q ^ m := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
            _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm2
        omega
    have hm1 : m = 1 := by
      by_cases h : m = 1
      · exact h
      · exfalso
        have h9 : 9 ≤ 3 ^ m := by
          calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        subst hq3; dsimp only [x] at hx3; omega
    have hS3 : S = 3 := by
      subst hq3; subst hm1
      have h2S : 2 ^ S = 8 := by omega
      by_cases h : S = 3
      · exact h
      · exfalso
        by_cases hlt : S < 3
        · have : 2 ^ S ≤ 4 := by
            calc 2 ^ S ≤ 2 ^ 2 := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
              _ = 4 := by decide
          omega
        · have : 16 ≤ 2 ^ S := by
            calc 16 = 2 ^ 4 := by decide
              _ ≤ 2 ^ S := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
          omega
    exact ⟨hq3, hm1, hS3⟩
  · rintro ⟨rfl, rfl, rfl⟩; decide

/-- **Theorem 25.3(b) (Complete Global Solution of `2 ^ S - 1 = q ^ (2 * m)` — ZERO SOLUTIONS!):** -/
theorem theorem_25_3_catalan_even_minus_one {q m S : Nat} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    2 ^ S ≠ q ^ (2 * m) + 1 := by
  intro heq
  have hq2m_ge : 4 ≤ q ^ (2 * m) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
      _ ≤ q ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  have hS2 : 2 ≤ S := by
    by_cases hlt : S < 2
    · have : 2 ^ S ≤ 2 := by
        cases S with | zero => decide | succ s' => cases s' with | zero => decide | succ _ => omega
      omega
    · omega
  have h2S4 : 2 ^ S % 4 = 0 := by
    have : 2 ^ S = 4 * 2 ^ (S - 2) := by
      have h' : S = 2 + (S - 2) := by omega
      conv => lhs; rw [h', Nat.pow_add]
    omega
  have hsq4 : (q ^ m * q ^ m) % 4 = 0 ∨ (q ^ m * q ^ m) % 4 = 1 := by
    have hr : q ^ m % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [Nat.mul_mod]
    have h0 : q ^ m % 4 = 0 ∨ q ^ m % 4 = 1 ∨ q ^ m % 4 = 2 ∨ q ^ m % 4 = 3 := by omega
    rcases h0 with h | h | h | h <;> simp [h]
  have hpow : q ^ (2 * m) = q ^ m * q ^ m := by rw [← Nat.pow_add, show m + m = 2 * m by omega]
  rw [hpow] at heq
  omega

/-- **Theorem 25.3(c) (Complete Solution of the Negative Even-Step `(2, q)`-Christoffel Equation —
UNIQUE SOLUTION `(q, K, S) = (3, 2, 3)`!):** -/
theorem theorem_25_3_negative_even_christoffel_unique
    {q m S : Nat} (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hm : 1 ≤ m) (hKS : 2 * m < S) (hcop_KS : Nat.Coprime (2 * m) S)
    (hneg : 2 ^ S < q ^ (2 * m)) (t : Nat)
    (hdvd : ((q : Int) ^ (2 * m) - (2 : Int) ^ S) ∣ rotChrBXY 2 q (2 * m) S t) :
    q = 3 ∧ m = 1 ∧ S = 3 := by
  have hcop := theorem_25_2_universal_two_q_christoffel_coprime hq3 hq_odd (by omega) hKS hcop_KS t
  have hdvd' : ((2 : Int) ^ S - (q : Int) ^ (2 * m)) ∣ rotChrBXY 2 q (2 * m) S t := by
    rcases hdvd with ⟨k, hk⟩
    exact ⟨-k, by rw [hk, Int.mul_neg, ← Int.neg_mul]; congr 1; omega⟩
  have hnat_dvd : ((2 : Int) ^ S - (q : Int) ^ (2 * m)).natAbs ∣ (rotChrBXY 2 q (2 * m) S t).natAbs :=
    Int.natAbs_dvd_natAbs.mpr hdvd'
  have hD_eq1 : ((2 : Int) ^ S - (q : Int) ^ (2 * m)).natAbs = 1 := by
    have h1 : Nat.gcd (rotChrBXY 2 q (2 * m) S t).natAbs ((2 : Int) ^ S - (q : Int) ^ (2 * m)).natAbs =
        ((2 : Int) ^ S - (q : Int) ^ (2 * m)).natAbs := Nat.gcd_eq_right hnat_dvd
    rw [hcop] at h1; exact h1.symm
  have hD_nat : q ^ (2 * m) - 2 ^ S = 1 := by
    have h1 : ((2 : Int) ^ S - (q : Int) ^ (2 * m)).natAbs = ((q : Int) ^ (2 * m) - (2 : Int) ^ S).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; omega
    have h2 : ((q : Int) ^ (2 * m) - (2 : Int) ^ S) = ((q ^ (2 * m) - 2 ^ S : Nat) : Int) := by
      rw [Int.ofNat_sub (Nat.le_of_lt hneg)]; push_cast; rfl
    rw [h1, h2, Int.natAbs_natCast] at hD_eq1; exact hD_eq1
  exact (theorem_25_3_catalan_even_plus_one (by omega) hm).mp (by omega)

/-! ## Section 4: Theorem 25.4 — Universal `(p, q)`-adic `W`-Window Perturbation Non-Vanishing Law -/

private theorem sumPosBXY_getD_decomp (X Y : Int) :
    ∀ (l : List Nat),
      sumPosBXY X Y l =
        ((List.range l.length).map (fun j => Y ^ (l.length - 1 - j) * X ^ (l.getD j 0))).sum := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumPosBXY, List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map, Nat.sub_zero, Nat.add_sub_cancel]
    have hget0 : (a :: l).getD 0 0 = a := rfl
    rw [hget0, ih]
    congr 1; congr 1
    apply List.map_congr_left
    intro j _
    dsimp only [Function.comp_def]
    have h1 : l.length - 1 - j = l.length - j.succ := by omega
    rw [h1]; rfl

/-- **Theorem 25.4 (Universal `(p, q)`-adic `W`-Window Perturbation Non-Vanishing Law — 100% Unconditional,
ALL Coprime `p, q ≥ 2`, ALL Contiguous Windows `[rMin, rMax]`!):**
For EVERY coprime `p, q ≥ 2`, EVERY strictly increasing `a'` of length `K` matching `chrPositions K S`
outside `[rMin, rMax]` (`rMin ≤ rMax < K`) with `a'[rMin] ≠ (rMin * S) / K`, letting
`e = min ((rMin * S) / K) (a'.getD rMin 0)`:
there exists `Ω : Int` such that
1. `sumPosBXY p q a' - sumPosBXY p q (chrPositions K S) = (p : Int) ^ e * (q : Int) ^ (K - 1 - rMax) * Ω`, AND
2. **`¬ ((p : Int) ∣ Ω)`** (hence strictly nonzero **`Ω ≠ 0`**)! -/
theorem theorem_25_4_universal_pq_window_nonvanishing
    {p q K S rMin rMax : Nat} {a' : List Nat}
    (hp2 : 2 ≤ p) (hcop_pq : Nat.Coprime p q) (hKS : K < S)
    (hlen : a'.length = K) (hrMin : rMin ≤ rMax) (hrMax : rMax < K)
    (hinc : ∀ i j, i < j → j < K → a'.getD i 0 < a'.getD j 0)
    (hout : ∀ j, j < K → (j < rMin ∨ rMax < j) → a'.getD j 0 = (j * S) / K)
    (hne : a'.getD rMin 0 ≠ (rMin * S) / K) :
    ∃ Ω : Int,
      sumPosBXY p q a' - sumPosBXY p q (chrPositions K S) =
        (p : Int) ^ (min ((rMin * S) / K) (a'.getD rMin 0)) * (q : Int) ^ (K - 1 - rMax) * Ω ∧
      ¬ ((p : Int) ∣ Ω) ∧ Ω ≠ 0 := by
  let c := chrPositions K S
  have hclen : c.length = K := by simp [c, chrPositions]
  have hcget : ∀ j, j < K → c.getD j 0 = (j * S) / K := by
    intro j hj; simp [c, chrPositions, List.getD, List.getElem?_range hj]
  have hcinc : ∀ i j, i < j → j < K → c.getD i 0 < c.getD j 0 := by
    intro i j hij hj
    rw [hcget i (by omega), hcget j hj]
    have hKpos : 0 < K := by omega
    have h1 : i * S + K ≤ j * S := by
      have : (i + 1) * S ≤ j * S := Nat.mul_le_mul_right S (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hdm := Nat.div_add_mod (i * S) K
    have hlt := Nat.mod_lt (i * S) hKpos
    have h2 : K * ((i * S) / K + 1) ≤ j * S := by rw [Nat.mul_add, Nat.mul_one]; omega
    have h3 : (i * S) / K + 1 ≤ (j * S) / K := (Nat.le_div_iff_mul_le hKpos).mpr (by rw [Nat.mul_comm]; exact h2)
    omega
  let e := min ((rMin * S) / K) (a'.getD rMin 0)
  -- Express `sumPosBXY p q a' - sumPosBXY p q c` as a sum over `j < K` of `q^(K-1-j) * (p^(a'[j]) - p^(c[j]))`!
  have hsum_sub : ∀ (f g : Nat → Int) (n : Nat),
      ((List.range n).map f).sum - ((List.range n).map g).sum =
        ((List.range n).map (fun j => f j - g j)).sum := by
    intro f g n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.map_append,
          List.sum_append, List.sum_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
      omega
  have hdiff_sum : sumPosBXY p q a' - sumPosBXY p q c =
      ((List.range K).map (fun j => (q : Int) ^ (K - 1 - j) * ((p : Int) ^ a'.getD j 0 - (p : Int) ^ c.getD j 0))).sum := by
    rw [sumPosBXY_getD_decomp, sumPosBXY_getD_decomp, hlen, hclen, hsum_sub]
    congr 1; apply List.map_congr_left
    intro j _; rw [Int.mul_sub]
  -- Define term-by-term quotient `term j`: `0` outside `[rMin, rMax]`, and
  -- `q^(rMax - j) * (p^(a'[j] - e) - p^(c[j] - e))` inside `[rMin, rMax]`!
  let term : Nat → Int := fun j =>
    if rMin ≤ j ∧ j ≤ rMax then
      (q : Int) ^ (rMax - j) * ((p : Int) ^ (a'.getD j 0 - e) - (p : Int) ^ (c.getD j 0 - e))
    else 0
  let Ω : Int := ((List.range K).map term).sum
  have hscale : ∀ (s : Int) (f : Nat → Int) (n : Nat),
      s * ((List.range n).map f).sum = ((List.range n).map (fun j => s * f j)).sum := by
    intro s f n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append, Int.mul_add, ih]
      simp
  have hfac_eq : sumPosBXY p q a' - sumPosBXY p q c =
      (p : Int) ^ e * (q : Int) ^ (K - 1 - rMax) * Ω := by
    rw [hdiff_sum, hscale]
    congr 1; apply List.map_congr_left
    intro j hj
    have hjK : j < K := List.mem_range.mp hj
    dsimp only [term]
    by_cases hin : rMin ≤ j ∧ j ≤ rMax
    · simp only [hin, and_self, ite_true]
      have ha_ge : e ≤ a'.getD j 0 := by
        by_cases he : j = rMin
        · rw [he]; exact Nat.min_le_right _ _
        · have := hinc rMin j (by omega) hjK; have := Nat.min_le_right ((rMin * S) / K) (a'.getD rMin 0); omega
      have hc_ge : e ≤ c.getD j 0 := by
        by_cases he : j = rMin
        · rw [he, hcget rMin (by omega)]; exact Nat.min_le_left _ _
        · have := hcinc rMin j (by omega) hjK; rw [hcget rMin (by omega)] at this
          have := Nat.min_le_left ((rMin * S) / K) (a'.getD rMin 0); omega
      have hqexp : K - 1 - j = (K - 1 - rMax) + (rMax - j) := by omega
      have hpa : (p : Int) ^ a'.getD j 0 = (p : Int) ^ e * (p : Int) ^ (a'.getD j 0 - e) := by
        rw [← Int.pow_add]; congr 1; omega
      have hpc : (p : Int) ^ c.getD j 0 = (p : Int) ^ e * (p : Int) ^ (c.getD j 0 - e) := by
        rw [← Int.pow_add]; congr 1; omega
      rw [hqexp, Int.pow_add, hpa, hpc, ← Int.mul_sub]; ac_rfl
    · simp only [hin, ite_false, Int.mul_zero]
      have hout_j : a'.getD j 0 = c.getD j 0 := by
        rw [hcget j hjK]; exact hout j hjK (by omega)
      rw [hout_j, Int.sub_self, Int.mul_zero]
  -- Show `(p : Int) ∣ term j` for every `j ≠ rMin`, while `¬ ((p : Int) ∣ term rMin)`!
  have hdiv_other : ∀ j, j < K → j ≠ rMin → (p : Int) ∣ term j := by
    intro j hjK hjne
    dsimp only [term]
    by_cases hin : rMin ≤ j ∧ j ≤ rMax
    · simp only [hin, and_self, ite_true]
      have ha_gt : e < a'.getD j 0 := by
        have := hinc rMin j (by omega) hjK; have := Nat.min_le_right ((rMin * S) / K) (a'.getD rMin 0); omega
      have hc_gt : e < c.getD j 0 := by
        have := hcinc rMin j (by omega) hjK; rw [hcget rMin (by omega)] at this
        have := Nat.min_le_left ((rMin * S) / K) (a'.getD rMin 0); omega
      have hpa : (p : Int) ∣ (p : Int) ^ (a'.getD j 0 - e) := by
        have h1 : a'.getD j 0 - e = (a'.getD j 0 - e - 1) + 1 := by omega
        rw [h1, Int.pow_succ]; exact ⟨(p : Int) ^ (a'.getD j 0 - e - 1), Int.mul_comm _ _⟩
      have hpc : (p : Int) ∣ (p : Int) ^ (c.getD j 0 - e) := by
        have h1 : c.getD j 0 - e = (c.getD j 0 - e - 1) + 1 := by omega
        rw [h1, Int.pow_succ]; exact ⟨(p : Int) ^ (c.getD j 0 - e - 1), Int.mul_comm _ _⟩
      rcases hpa with ⟨ka, hka⟩; rcases hpc with ⟨kc, hkc⟩
      exact ⟨(q : Int) ^ (rMax - j) * (ka - kc), by rw [hka, hkc, ← Int.mul_sub]; ac_rfl⟩
    · simp only [hin, ite_false]; exact ⟨0, by simp⟩
  have hndiv_rMin : ¬ ((p : Int) ∣ term rMin) := by
    intro hdvd
    dsimp only [term] at hdvd
    have hin : rMin ≤ rMin ∧ rMin ≤ rMax := ⟨Nat.le_refl _, hrMin⟩
    simp only [hin, and_self, ite_true] at hdvd
    rw [hcget rMin (by omega)] at hdvd
    -- Either `e = (rMin*S)/K < a'[rMin]` (so `p^(a'-e) - 1 ≡ -1 mod p`) or `e = a'[rMin] < (rMin*S)/K` (so `1 - p^(c-e) ≡ 1 mod p`)!
    have hq_dvd : (p : Int) ∣ (q : Int) ^ (rMax - rMin) := by
      by_cases hlt : (rMin * S) / K < a'.getD rMin 0
      · have he_eq : e = (rMin * S) / K := Nat.min_eq_left (Nat.le_of_lt hlt)
        rw [he_eq, Nat.sub_self, Int.pow_zero] at hdvd
        have hpa : (p : Int) ∣ (p : Int) ^ (a'.getD rMin 0 - (rMin * S) / K) := by
          have h1 : a'.getD rMin 0 - (rMin * S) / K = (a'.getD rMin 0 - (rMin * S) / K - 1) + 1 := by omega
          rw [h1, Int.pow_succ]; exact ⟨_, Int.mul_comm _ _⟩
        rcases hdvd with ⟨k1, hk1⟩; rcases hpa with ⟨k2, hk2⟩
        exact ⟨(q : Int) ^ (rMax - rMin) * k2 - k1, by
          rw [Int.mul_sub, ← hk1, Int.mul_sub, Int.mul_one, hk2]
          have hcomm : (p : Int) * ((q : Int) ^ (rMax - rMin) * k2) = (q : Int) ^ (rMax - rMin) * ((p : Int) * k2) := by ac_rfl
          omega⟩
      · have hlt' : a'.getD rMin 0 < (rMin * S) / K := by omega
        have he_eq : e = a'.getD rMin 0 := Nat.min_eq_right (Nat.le_of_lt hlt')
        rw [he_eq, Nat.sub_self, Int.pow_zero] at hdvd
        have hpc : (p : Int) ∣ (p : Int) ^ ((rMin * S) / K - a'.getD rMin 0) := by
          have h1 : (rMin * S) / K - a'.getD rMin 0 = ((rMin * S) / K - a'.getD rMin 0 - 1) + 1 := by omega
          rw [h1, Int.pow_succ]; exact ⟨_, Int.mul_comm _ _⟩
        rcases hdvd with ⟨k1, hk1⟩; rcases hpc with ⟨k2, hk2⟩
        exact ⟨k1 + (q : Int) ^ (rMax - rMin) * k2, by
          rw [Int.mul_add, ← hk1, Int.mul_sub, Int.mul_one, hk2]
          have hcomm : (p : Int) * ((q : Int) ^ (rMax - rMin) * k2) = (q : Int) ^ (rMax - rMin) * ((p : Int) * k2) := by ac_rfl
          omega⟩
    have hnat_p : p ∣ q ^ (rMax - rMin) := Int.ofNat_dvd.mp (by simpa using hq_dvd)
    have hcop_pow : Nat.Coprime p (q ^ (rMax - rMin)) := hcop_pq.pow_right _
    have hp1 : p = 1 := by
      have := Nat.gcd_eq_left hnat_p; rw [hcop_pow] at this; exact this.symm
    omega
  -- Sum over `j < K`: `Ω - term rMin` is divisible by `p`, so `¬ ((p : Int) ∣ Ω)`!
  have hndiv_Ω : ¬ ((p : Int) ∣ Ω) := by
    have hsum_split : ∀ n, rMin < n → n ≤ K → (p : Int) ∣ (((List.range n).map term).sum - term rMin) := by
      intro n
      induction n with
      | zero => intro h _; omega
      | succ n ih =>
        intro hrn hnK
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
        by_cases heq : n = rMin
        · subst heq
          have hall : ∀ m, m ≤ n → (p : Int) ∣ ((List.range m).map term).sum := by
            intro m; induction m with
            | zero => intro _; exact ⟨0, by simp⟩
            | succ m ihm =>
              intro hm
              rw [List.range_succ, List.map_append, List.sum_append]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
              rcases ihm (by omega) with ⟨k1, hk1⟩
              rcases hdiv_other m (by omega) (by omega) with ⟨k2, hk2⟩
              exact ⟨k1 + k2, by rw [Int.mul_add, ← hk1, ← hk2]⟩
          rcases hall n (Nat.le_refl n) with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        · rcases ih (by omega) (by omega) with ⟨k1, hk1⟩
          rcases hdiv_other n (by omega) heq with ⟨k2, hk2⟩
          exact ⟨k1 + k2, by rw [Int.mul_add, ← hk1, ← hk2]; omega⟩
    intro hΩ
    rcases hΩ with ⟨k1, hk1⟩
    rcases hsum_split K (by omega) (Nat.le_refl K) with ⟨k2, hk2⟩
    exact hndiv_rMin ⟨k1 - k2, by rw [Int.mul_sub, ← hk1, ← hk2]; omega⟩
  exact ⟨Ω, hfac_eq, hndiv_Ω, fun h0 => hndiv_Ω (by rw [h0]; exact ⟨0, by simp⟩)⟩

/-! ## Section 5: Theorem 25.5 — Universal `(p, q)`-Affine Collision Identity & Generalized Height-Slice Law -/

/-- A generalized `(p, q)`-affine map `T : Nat → Nat` (`2 ≤ p < q`) with step-type predicate
`isGrowth : Nat → Bool` and shift function `shift : Nat → Nat` satisfying:
- on divisible steps (`isGrowth n = false`): `p * T n = n`,
- on growth steps (`isGrowth n = true`): `p * T n = q * n + shift n` with `shift n < q`. -/
structure IsPQAffineMap (p q : Nat) (T : Nat → Nat) (isGrowth : Nat → Bool) (shift : Nat → Nat) : Prop where
  hp : 2 ≤ p
  hpq : p < q
  hdiv : ∀ n, isGrowth n = false → p * T n = n
  hgrow : ∀ n, isGrowth n = true → p * T n = q * n + shift n ∧ shift n < q

/-- Count growth steps along `L` iterations of `T` starting at `x`. -/
def pqGrowthCount (T : Nat → Nat) (isGrowth : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, x => (if isGrowth x = true then 1 else 0) + pqGrowthCount T isGrowth L (T x)

private theorem iter_step_right_25 (f : Nat → Nat) (n x : Nat) :
    iter f (n + 1) x = f (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iter_succ, ih (f x), iter_succ]

/-- **Theorem 25.5(a) (Exact Universal `(p, q)`-Affine Collision Identity — 100% Unconditional!):**
For EVERY coprime `2 ≤ p < q`, EVERY `(p, q)`-affine map `T`, and ANY `a < b` sharing the same
length-`L` step-type and shift itinerary:
1. `p ^ L * (iter T L b - iter T L a) = q ^ R * (b - a)` (`R = pqGrowthCount T isGrowth L a`),
2. `p ^ L ≤ b - a` AND `q ^ R ≤ iter T L b - iter T L a`! -/
theorem theorem_25_5_universal_pq_collision
    {p q L a b : Nat} {T : Nat → Nat} {isGrowth : Nat → Bool} {shift : Nat → Nat}
    (hmap : IsPQAffineMap p q T isGrowth shift) (hcop : Nat.Coprime p q)
    (hlt : a < b)
    (hagree_type : ∀ t, t < L → isGrowth (iter T t a) = isGrowth (iter T t b))
    (hagree_shift : ∀ t, t < L → isGrowth (iter T t a) = true → shift (iter T t a) = shift (iter T t b)) :
    iter T L a < iter T L b ∧
    p ^ L * (iter T L b - iter T L a) = q ^ pqGrowthCount T isGrowth L a * (b - a) ∧
    p ^ L ≤ b - a ∧
    q ^ pqGrowthCount T isGrowth L a ≤ iter T L b - iter T L a := by
  have hmain : ∀ (L a b : Nat), a < b →
      (∀ t, t < L → isGrowth (iter T t a) = isGrowth (iter T t b)) →
      (∀ t, t < L → isGrowth (iter T t a) = true → shift (iter T t a) = shift (iter T t b)) →
      iter T L a < iter T L b ∧
      p ^ L * (iter T L b - iter T L a) = q ^ pqGrowthCount T isGrowth L a * (b - a) := by
    intro L
    induction L with
    | zero => intro a b hab _ _; exact ⟨hab, by simp [iter, pqGrowthCount]⟩
    | succ L ih =>
      intro a b hab ht hs
      have ht0 : isGrowth a = isGrowth b := ht 0 (by omega)
      have hp_pos : 0 < p := by have := hmap.hp; omega
      have hq_pos : 0 < q := by have := hmap.hp; have := hmap.hpq; omega
      cases hga : isGrowth a
      · have hgb : isGrowth b = false := by rw [← ht0, hga]
        have hda := hmap.hdiv a hga
        have hdb := hmap.hdiv b hgb
        have hTab : T a < T b := by
          have : p * T a < p * T b := by omega
          exact Nat.lt_of_mul_lt_mul_left this
        have hstep_diff : p * (T b - T a) = b - a := by rw [Nat.mul_sub]; omega
        rcases ih (T a) (T b) hTab
          (fun t htl => by have := ht (t + 1) (by omega); simpa [iter_succ] using this)
          (fun t htl hg => by have := hs (t + 1) (by omega) (by simpa [iter_succ] using hg); simpa [iter_succ] using this)
          with ⟨hiter_lt, hiter_eq⟩
        refine ⟨by simpa [iter_succ] using hiter_lt, ?_⟩
        simp only [pqGrowthCount, hga, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, iter_succ, Nat.pow_succ]
        calc p ^ L * p * (iter T L (T b) - iter T L (T a))
            = p * (p ^ L * (iter T L (T b) - iter T L (T a))) := by
              rw [Nat.mul_comm (p ^ L) p, Nat.mul_assoc]
          _ = p * (q ^ pqGrowthCount T isGrowth L (T a) * (T b - T a)) := by rw [hiter_eq]
          _ = q ^ pqGrowthCount T isGrowth L (T a) * (p * (T b - T a)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm p _, Nat.mul_assoc]
          _ = q ^ pqGrowthCount T isGrowth L (T a) * (b - a) := by rw [hstep_diff]
      · have hgb : isGrowth b = true := by rw [← ht0, hga]
        have hga_eq := (hmap.hgrow a hga).1
        have hgb_eq := (hmap.hgrow b hgb).1
        have hs0 : shift a = shift b := hs 0 (by omega) hga
        have hTab : T a < T b := by
          have : p * T a < p * T b := by
            have hqab : q * a < q * b := Nat.mul_lt_mul_of_pos_left hab hq_pos
            omega
          exact Nat.lt_of_mul_lt_mul_left this
        have hstep_diff : p * (T b - T a) = q * (b - a) := by
          rw [Nat.mul_sub, Nat.mul_sub]; omega
        rcases ih (T a) (T b) hTab
          (fun t htl => by have := ht (t + 1) (by omega); simpa [iter_succ] using this)
          (fun t htl hg => by have := hs (t + 1) (by omega) (by simpa [iter_succ] using hg); simpa [iter_succ] using this)
          with ⟨hiter_lt, hiter_eq⟩
        refine ⟨by simpa [iter_succ] using hiter_lt, ?_⟩
        simp only [pqGrowthCount, hga, ↓reduceIte, iter_succ, Nat.pow_succ]
        have hq1 : q ^ (1 + pqGrowthCount T isGrowth L (T a)) = q ^ pqGrowthCount T isGrowth L (T a) * q := by
          rw [Nat.add_comm 1, Nat.pow_succ]
        rw [hq1]
        calc p ^ L * p * (iter T L (T b) - iter T L (T a))
            = p * (p ^ L * (iter T L (T b) - iter T L (T a))) := by
              rw [Nat.mul_comm (p ^ L) p, Nat.mul_assoc]
          _ = p * (q ^ pqGrowthCount T isGrowth L (T a) * (T b - T a)) := by rw [hiter_eq]
          _ = q ^ pqGrowthCount T isGrowth L (T a) * (p * (T b - T a)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm p _, Nat.mul_assoc]
          _ = q ^ pqGrowthCount T isGrowth L (T a) * (q * (b - a)) := by rw [hstep_diff]
          _ = q ^ pqGrowthCount T isGrowth L (T a) * q * (b - a) := by rw [Nat.mul_assoc]
  rcases hmain L a b hlt hagree_type hagree_shift with ⟨hiter_lt, heq⟩
  have hcop_pow : Nat.Coprime (p ^ L) (q ^ pqGrowthCount T isGrowth L a) := hcop.pow L _
  have hdvd_p : p ^ L ∣ b - a :=
    hcop_pow.dvd_of_dvd_mul_left ⟨iter T L b - iter T L a, heq.symm⟩
  have hdvd_q : q ^ pqGrowthCount T isGrowth L a ∣ iter T L b - iter T L a :=
    hcop_pow.symm.dvd_of_dvd_mul_left ⟨b - a, heq⟩
  exact ⟨hiter_lt, heq, Nat.le_of_dvd (by omega) hdvd_p, Nat.le_of_dvd (by omega) hdvd_q⟩

/-- **Theorem 25.5(b) (Exact Universal `(p, q)`-Growth Ceiling & Decay Floor — 100% Unconditional!):**
For EVERY `(p, q)`-affine map `T` (`shift n < q`):
1. `p ^ L * (iter T L x + (q - 1)) ≤ q ^ L * (x + (q - 1))`, AND
2. `x ≤ p ^ d * iter T d x`! -/
theorem theorem_25_5_universal_pq_growth_and_decay
    {p q : Nat} {T : Nat → Nat} {isGrowth : Nat → Bool} {shift : Nat → Nat}
    (hmap : IsPQAffineMap p q T isGrowth shift) :
    (∀ L x, p ^ L * (iter T L x + (q - 1)) ≤ q ^ L * (x + (q - 1))) ∧
    (∀ d x, x ≤ p ^ d * iter T d x) := by
  have hpq : p < q := hmap.hpq
  have hp : 2 ≤ p := hmap.hp
  have h1grow : ∀ y, p * (T y + (q - 1)) ≤ q * (y + (q - 1)) := by
    intro y
    cases hg : isGrowth y
    · have hd := hmap.hdiv y hg
      rw [Nat.mul_add, hd, Nat.mul_add]
      have hqy : y ≤ q * y := Nat.le_mul_of_pos_left y (by omega)
      have hqp : p * (q - 1) ≤ q * (q - 1) := Nat.mul_le_mul_right (q - 1) (by omega)
      omega
    · rcases hmap.hgrow y hg with ⟨hgr, hs⟩
      rw [Nat.mul_add, hgr, Nat.mul_add]
      have hqp : (p + 1) * (q - 1) ≤ q * (q - 1) := Nat.mul_le_mul_right (q - 1) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hqp
      omega
  have h1dec : ∀ y, y ≤ p * T y := by
    intro y
    cases hg : isGrowth y
    · have hd := hmap.hdiv y hg; omega
    · rcases hmap.hgrow y hg with ⟨hgr, _⟩
      have hqy : y ≤ q * y := Nat.le_mul_of_pos_left y (by omega)
      omega
  constructor
  · intro L x
    induction L with
    | zero => simp [iter]
    | succ L ih =>
      rw [iter_step_right_25, Nat.pow_succ, Nat.pow_succ]
      calc p ^ L * p * (T (iter T L x) + (q - 1))
          = p ^ L * (p * (T (iter T L x) + (q - 1))) := by rw [Nat.mul_assoc]
        _ ≤ p ^ L * (q * (iter T L x + (q - 1))) := Nat.mul_le_mul_left _ (h1grow _)
        _ = q * (p ^ L * (iter T L x + (q - 1))) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (p ^ L) q, Nat.mul_assoc]
        _ ≤ q * (q ^ L * (x + (q - 1))) := Nat.mul_le_mul_left q ih
        _ = q ^ L * q * (x + (q - 1)) := by rw [← Nat.mul_assoc, Nat.mul_comm q (q ^ L)]
  · intro d x
    induction d with
    | zero => simp [iter]
    | succ d ih =>
      rw [iter_step_right_25, Nat.pow_succ]
      calc x ≤ p ^ d * iter T d x := ih
        _ ≤ p ^ d * (p * T (iter T d x)) := Nat.mul_le_mul_left _ (h1dec _)
        _ = p ^ d * p * T (iter T d x) := by rw [Nat.mul_assoc]

/-- **Theorem 25.5(c) (Universal `(p, q)`-Height-Slice Excursion Complexity Law — 100% Unconditional!):**
If a `(p, q)`-affine orbit climbs from `x` in `rUp` steps to `iter T rUp x + (q - 1) > p ^ H * (x + (q - 1))`,
then **`p ^ (rUp + H) < q ^ rUp`** (giving critical complexity slope
`α_*(p, q) = ln q / ln (q / p)` for the combined ascent+descent excursion `rUp + H`)! -/
theorem theorem_25_5_pq_height_slice_excursion
    {p q rUp H x : Nat} {T : Nat → Nat} {isGrowth : Nat → Bool} {shift : Nat → Nat}
    (hmap : IsPQAffineMap p q T isGrowth shift)
    (hexc : p ^ H * (x + (q - 1)) < iter T rUp x + (q - 1)) :
    p ^ (rUp + H) < q ^ rUp := by
  have hp : 2 ≤ p := hmap.hp
  have hpq : p < q := hmap.hpq
  have hgrow := (theorem_25_5_universal_pq_growth_and_decay hmap).1 rUp x
  have hpos : 0 < x + (q - 1) := by omega
  have hp_pos : 0 < p ^ rUp := Nat.pos_of_ne_zero (by
    intro h0; exact (by omega : p ≠ 0) (Nat.pow_eq_zero.mp h0).1)
  have h1 : p ^ (rUp + H) * (x + (q - 1)) < q ^ rUp * (x + (q - 1)) := by
    calc p ^ (rUp + H) * (x + (q - 1))
        = p ^ rUp * (p ^ H * (x + (q - 1))) := by rw [Nat.pow_add, Nat.mul_assoc]
      _ < p ^ rUp * (iter T rUp x + (q - 1)) := Nat.mul_lt_mul_of_pos_left hexc hp_pos
      _ ≤ q ^ rUp * (x + (q - 1)) := hgrow
  exact Nat.lt_of_mul_lt_mul_right h1

end CollatzResearch
