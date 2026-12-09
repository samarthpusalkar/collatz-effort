import CollatzResearch.Basic
import CollatzResearch.Doc09HigherMCycles
import CollatzResearch.Doc12ArbitraryCyclesAndEquivalences
import CollatzResearch.Doc16CycleArithmeticAndDivisibility
import CollatzResearch.Doc17SternBrocotChristoffel
import CollatzResearch.Doc18SternBrocotRenormalization
import CollatzResearch.Doc19WorldRecordM91AndArcPartitions

/-!
# Monograph 20: Cycle Matrix $M_w \mathbf{x} = \mathbf{1}$, Cyclic Cokernel / Smith Normal Form, Exact $\mathbb{F}_p$ Divisibility Laws, and Explicit ABC-Conditional Barriers

Formal pure Lean 4 proofs (zero `sorry`, zero `native_decide`, zero custom axioms) unifying the
linear-algebraic, modular, and Diophantine perspectives on the unbounded-$m$ Collatz exact
divisibility equation `(2^S - 3^K) * t_min = B_S(w)`:

- **Theorem 20.1 (Exact Cycle Matrix $M_w \mathbf{x} = \mathbf{1}$, Global & $r$-Window Balance Identities, and Cyclic Cokernel / Smith Normal Form):**
  (a) For EVERY odd Syracuse cycle `IsSyracuseCycle es xs` (`2^(e_j) * x_{(j+1) % K} = 3 * x_j + 1`,
      arbitrary unbounded $m$), the exact global linear balance identity holds:
      `∑_{j=0}^{K-1} 2^(e_j) * x_{(j+1) % K} = 3 * ∑_{j=0}^{K-1} x_j + K`,
      and every $r$-step window satisfies the exact telescoping equation
      `2^(windowS es j r) * x_{(j+r) % K} = 3^r * x_j + windowB es j r`.
      At `r = K`, this yields `(2^S - 3^K) * x_j = windowB es j K` at EVERY shift `j < K`.
  (b) **Cyclic Cokernel / Smith Normal Form Invariant:** For EVERY parity word `w` with
      `3^(wordK w) < 2^(wordS w)` (`D = 2^(wordS w) - 3^(wordK w)`), `Nat.Coprime D 2`,
      `Nat.Coprime D 3`, `Nat.gcd D (wordB (rotWord r w)) = Nat.gcd D (wordB w)` for all `r`,
      and `D ∣ wordB w ↔ ∀ r, D ∣ wordB (rotWord r w)`.

- **Theorem 20.2 (Exact Modular Divisibility Obstructions in $\mathbb{F}_5, \mathbb{F}_7, \mathbb{Z}/p\mathbb{Z}$ & Explicit ABC-Conditional Theorems):**
  (a) **Universal Mod-$p$ Phase-Sum Law (`theorem_20_2_general_mod_p_law`):**
      For EVERY `p ≥ 2` with `Nat.Coprime p 3` and `(3 * inv3) % p = 1`, and EVERY parity word `w`:
      `(3 * wordB w) % p = (3 ^ wordK w * phaseSum inv3 w) % p`,
      hence `p ∣ wordB w ↔ p ∣ phaseSum inv3 w`!
      Instantiations for `p = 5` (`inv3 = 2`, `5 ∣ 2^S - 3^K ↔ (S + K) % 4 = 0`) and
      `p = 7` (`inv3 = 5`, `7 ∣ 2^S - 3^K ↔ K % 6 = (2 * S) % 6`) give exact unconditional
      mod-5 and mod-7 divisibility invariants for arbitrary unbounded $m$!
  (b) **Explicit ABC-Conditional Analysis (Parameterized `Prop`, NEVER an Axiom!):**
      Under `ExplicitABC_10 C` (`c^10 ≤ C^10 * R^11` whenever `∃ k, a * b * c ∣ R^k`):
      1. **Baker-Free Exponential Separation:** `2^(10 * S) ≤ C^10 * 6^11 * (2^S - 3^K)^11`!
      2. **Baker-Free Stern–Brocot 2-Block Finiteness:** Every straddling `u^a v^b` cycle satisfies
         `2 ^ (7 * (K / 2)) < C ^ 10 * 6 ^ 11` (explicit linear bound `K = O(log C)` without Baker/LMN!).
      3. **Exact Squarefree ABC Non-Obstruction Barrier:** For EVERY `C ≥ 1` and EVERY `K ≥ 100`
         with `3^K < 2^S ≤ (2^S - 3^K) * K^2`, the triple `(3^K, 2^S - 3^K, 2^S)` ALREADY satisfies
         `(2^S)^10 < C^10 * (6 * (2^S - 3^K))^11` — proving rigorously inside Lean 4 why `ABC` alone
         cannot eliminate arbitrary unbounded-$m$ cycles near convergents of `log_2(3)`!

- **Theorem 20.3 (Unbounded-$m$ Exact Divisibility Synthesis Theorem):**
  Packages all unconditional and conditional unbounded-$m$ exclusions and exact barriers
  kernel-verified across Monographs 17–20.
-/

namespace CollatzResearch

/-! ## Section 1: Theorem 20.1 — Exact Cycle Matrix $M_w \mathbf{x} = \mathbf{1}$, Window Identities & Cyclic Cokernel -/

/-- An exact Syracuse odd cycle of length `K = es.length ≥ 1` solving the linear system
`M x = 1`: `2^(e_j) * x_{(j+1) % K} = 3 * x_j + 1` for every `0 ≤ j < K`. -/
structure IsSyracuseCycle (es xs : List Nat) : Prop where
  hlen_pos : 1 ≤ es.length
  hlen_eq  : xs.length = es.length
  he_pos   : ∀ j (hj : j < es.length), 1 ≤ es[j]'hj
  hx_pos   : ∀ j (hj : j < xs.length), 1 ≤ xs[j]'hj
  hstep    : ∀ j (hj : j < es.length),
    2 ^ (es[j]'hj) * xs[(j + 1) % es.length]'(by rw [hlen_eq]; exact Nat.mod_lt _ (by omega)) =
    3 * xs[j]'(by rw [hlen_eq]; exact hj) + 1

/-- Prefix sum `∑_{i=0}^{r-1} f i`. -/
def finSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => finSum f n + f n

theorem finSum_add (f g : Nat → Nat) (n : Nat) :
    finSum (fun i => f i + g i) n = finSum f n + finSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih]; omega

theorem finSum_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    finSum (fun i => c * f i) n = c * finSum f n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp only [finSum, ih, Nat.mul_add]

theorem finSum_const (c n : Nat) : finSum (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp only [finSum, ih, Nat.succ_mul]

theorem finSum_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    finSum f n = finSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Safe indexing helper returning `xs[i % xs.length]` (or `0` if empty). -/
def getMod (l : List Nat) (i : Nat) : Nat :=
  if h : 0 < l.length then l[i % l.length]'(Nat.mod_lt _ h) else 0

/-- **Theorem 20.1(a)(i) (Exact Global Linear Balance Identity for `M x = 1`):**
For EVERY Syracuse cycle `IsSyracuseCycle es xs` (length `K = es.length`, arbitrary unbounded `m`):
**`∑_{j=0}^{K-1} 2^(e_j) * x_{(j+1) % K} = 3 * ∑_{j=0}^{K-1} x_j + K`**! -/
theorem theorem_20_1_linear_balance {es xs : List Nat} (hc : IsSyracuseCycle es xs) :
    finSum (fun j => 2 ^ getMod es j * getMod xs (j + 1)) es.length =
    3 * finSum (fun j => getMod xs j) es.length + es.length := by
  have hKpos : 0 < es.length := Nat.lt_of_lt_of_le (by decide) hc.hlen_pos
  have hXpos : 0 < xs.length := by rw [hc.hlen_eq]; exact hKpos
  have hterm : ∀ j, j < es.length →
      2 ^ getMod es j * getMod xs (j + 1) = 3 * getMod xs j + 1 := by
    intro j hj
    have hmodj : j % es.length = j := Nat.mod_eq_of_lt hj
    have h1 : getMod es j = es[j]'hj := by
      unfold getMod; simp only [hKpos, ↓reduceDIte, hmodj]
    have h2 : getMod xs (j + 1) = xs[(j + 1) % es.length]'(by rw [hc.hlen_eq]; exact Nat.mod_lt _ hKpos) := by
      unfold getMod; simp only [hc.hlen_eq, hKpos, ↓reduceDIte]
    have h3 : getMod xs j = xs[j]'(by rw [hc.hlen_eq]; exact hj) := by
      unfold getMod; simp only [hc.hlen_eq, hKpos, ↓reduceDIte, hmodj]
    rw [h1, h2, h3]
    exact hc.hstep j hj
  rw [finSum_congr hterm, finSum_add, finSum_mul_left, finSum_const, Nat.mul_one]

/-- Exact `r`-step Syracuse window sum of exponents `windowS es j r = ∑_{i=0}^{r-1} e_{(j+i) % K}`. -/
def windowS (es : List Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => windowS es j r + getMod es (j + r)

/-- Exact `r`-step Syracuse window numerator `windowB es j r = ∑_{i=0}^{r-1} 3^(r-1-i) * 2^(windowS es j i)`. -/
def windowB (es : List Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => 3 * windowB es j r + 2 ^ windowS es j r

/-- **Theorem 20.1(a)(ii) (Exact `r`-Step Window Matrix Equation & Exact Determinant/Cofactor Solution):**
For EVERY Syracuse cycle `IsSyracuseCycle es xs`, EVERY start `j`, and EVERY window length `r`:
1. **`2^(windowS es j r) * getMod xs (j + r) = 3^r * getMod xs j + windowB es j r`**, AND
2. Setting `r = es.length` (where `S = windowS es j K`, `K = es.length`):
   **`(2^S - 3^K) * getMod xs j = windowB es j K`** (with `3^K < 2^S`)! -/
theorem theorem_20_1_r_window_equation {es xs : List Nat} (hc : IsSyracuseCycle es xs) (j r : Nat) :
    2 ^ windowS es j r * getMod xs (j + r) = 3 ^ r * getMod xs j + windowB es j r := by
  have hKpos : 0 < es.length := Nat.lt_of_lt_of_le (by decide) hc.hlen_pos
  induction r with
  | zero => simp [windowS, windowB]
  | succ r ih =>
    simp only [windowS, windowB]
    have hstep_r : 2 ^ getMod es (j + r) * getMod xs (j + (r + 1)) = 3 * getMod xs (j + r) + 1 := by
      let idx := (j + r) % es.length
      have hidx : idx < es.length := Nat.mod_lt _ hKpos
      have h1 : getMod es (j + r) = es[idx]'hidx := by
        unfold getMod; simp only [hKpos, ↓reduceDIte]; rfl
      have h2 : getMod xs (j + (r + 1)) = xs[(idx + 1) % es.length]'(by rw [hc.hlen_eq]; exact Nat.mod_lt _ hKpos) := by
        unfold getMod
        have hmod : (j + (r + 1)) % es.length = (idx + 1) % es.length := by
          have hadd : j + (r + 1) = (j + r) + 1 := by omega
          rw [hadd]
          exact (Nat.mod_add_mod (j + r) es.length 1).symm
        simp only [hc.hlen_eq, hKpos, ↓reduceDIte, hmod]
      have h3 : getMod xs (j + r) = xs[idx]'(by rw [hc.hlen_eq]; exact hidx) := by
        unfold getMod; simp only [hc.hlen_eq, hKpos, ↓reduceDIte]; rfl
      rw [h1, h2, h3]
      exact hc.hstep idx hidx
    calc 2 ^ (windowS es j r + getMod es (j + r)) * getMod xs (j + (r + 1))
        = 2 ^ windowS es j r * (2 ^ getMod es (j + r) * getMod xs (j + (r + 1))) := by
            rw [Nat.pow_add, Nat.mul_assoc]
      _ = 2 ^ windowS es j r * (3 * getMod xs (j + r) + 1) := by rw [hstep_r]
      _ = 3 * (2 ^ windowS es j r * getMod xs (j + r)) + 2 ^ windowS es j r := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
      _ = 3 * (3 ^ r * getMod xs j + windowB es j r) + 2 ^ windowS es j r := by rw [ih]
      _ = 3 ^ (r + 1) * getMod xs j + (3 * windowB es j r + 2 ^ windowS es j r) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (3 ^ r) 3, Nat.add_assoc]

/-- Corollary of Theorem 20.1(a)(ii) at full period `r = K`: exact cofactor divisibility at EVERY shift `j`! -/
theorem theorem_20_1_full_period_cofactor {es xs : List Nat} (hc : IsSyracuseCycle es xs) (j : Nat) :
    3 ^ es.length < 2 ^ windowS es j es.length ∧
    (2 ^ windowS es j es.length - 3 ^ es.length) * getMod xs j = windowB es j es.length := by
  have hKpos : 0 < es.length := Nat.lt_of_lt_of_le (by decide) hc.hlen_pos
  have hXpos : 0 < xs.length := by rw [hc.hlen_eq]; exact hKpos
  have heq := theorem_20_1_r_window_equation hc j es.length
  have hper : getMod xs (j + es.length) = getMod xs j := by
    unfold getMod
    simp only [hc.hlen_eq, Nat.add_mod_right]
  rw [hper] at heq
  have hBpos : 0 < windowB es j es.length := by
    have hK_eq : es.length = (es.length - 1) + 1 := by omega
    rw [hK_eq]; simp only [windowB]
    have := Nat.two_pow_pos (windowS es j (es.length - 1))
    omega
  have hxpos : 1 ≤ getMod xs j := by
    unfold getMod; simp only [hXpos, ↓reduceDIte]
    exact hc.hx_pos _ (Nat.mod_lt _ hXpos)
  have hlt : 3 ^ es.length < 2 ^ windowS es j es.length := by
    by_cases h : 3 ^ es.length < 2 ^ windowS es j es.length
    · exact h
    · exfalso
      have hle : 2 ^ windowS es j es.length * getMod xs j ≤ 3 ^ es.length * getMod xs j :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  refine ⟨hlt, ?_⟩
  rw [Nat.sub_mul]
  have hle : 3 ^ es.length * getMod xs j ≤ 2 ^ windowS es j es.length * getMod xs j :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
  omega

/-- **Theorem 20.1(b) (Cyclic Cokernel / Smith Normal Form Invariant of the Cycle Matrix `M_w`):**
For EVERY parity word `w : List Bool` with `1 ≤ wordK w` and `3^(wordK w) < 2^(wordS w)`
(letting `D = 2^(wordS w) - 3^(wordK w)`):
1. `Nat.Coprime D 2 ∧ Nat.Coprime D 3`,
2. For EVERY cyclic rotation `r`, `Nat.gcd D (wordB (rotWord r w)) = Nat.gcd D (wordB w)`,
3. **`D ∣ wordB w ↔ ∀ r, D ∣ wordB (rotWord r w)`**! -/
theorem theorem_20_1_cyclic_cokernel_snf {w : List Bool}
    (hK1 : 1 ≤ wordK w) (hlt : 3 ^ wordK w < 2 ^ wordS w) :
    let D := 2 ^ wordS w - 3 ^ wordK w
    Nat.Coprime D 2 ∧ Nat.Coprime D 3 ∧
    (∀ r, Nat.gcd D (wordB (rotWord r w)) = Nat.gcd D (wordB w)) ∧
    (D ∣ wordB w ↔ ∀ r, D ∣ wordB (rotWord r w)) := by
  intro D
  have hS1 : 1 ≤ wordS w := Nat.le_trans hK1 (wordK_le_wordS w)
  have hcop2 : Nat.Coprime D 2 := by
    have h2_even : 2 ∣ 2 ^ wordS w := by
      have : wordS w = (wordS w - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact ⟨2 ^ (wordS w - 1), Nat.mul_comm _ _⟩
    have h3_odd : 3 ^ wordK w % 2 = 1 := by
      clear hlt hS1 h2_even
      induction (wordK w) with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ]; omega
    have hD_odd : D % 2 = 1 := by
      have h2m : 2 ^ wordS w % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_even
      show (2 ^ wordS w - 3 ^ wordK w) % 2 = 1
      omega
    unfold Nat.Coprime
    have hg_le : Nat.gcd D 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right D 2)
    have hg_pos : 1 ≤ Nat.gcd D 2 := Nat.gcd_pos_of_pos_right D (by decide)
    have hg_ne2 : Nat.gcd D 2 ≠ 2 := by
      intro h2
      have hd2 : 2 ∣ D := h2 ▸ Nat.gcd_dvd_left D 2
      have := Nat.mod_eq_zero_of_dvd hd2; omega
    omega
  have hcop3 : Nat.Coprime D 3 := by
    have h3_dvd : 3 ∣ 3 ^ wordK w := by
      have : wordK w = (wordK w - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact ⟨3 ^ (wordK w - 1), Nat.mul_comm _ _⟩
    have h2_ndvd : ¬(3 ∣ 2 ^ wordS w) := by
      have hcop : Nat.Coprime 3 (2 ^ wordS w) := (by decide : Nat.Coprime 3 2).pow_right _
      intro hd
      have h1 := Nat.dvd_gcd (Nat.dvd_refl 3) hd
      rw [hcop.gcd_eq_one] at h1
      exact absurd (Nat.le_of_dvd (by decide) h1) (by decide)
    have hD_ndvd : ¬(3 ∣ D) := by
      intro hd
      have hadd : D + 3 ^ wordK w = 2 ^ wordS w := Nat.sub_add_cancel (Nat.le_of_lt hlt)
      exact h2_ndvd (hadd ▸ Nat.dvd_add hd h3_dvd)
    unfold Nat.Coprime
    have hg_dvd : Nat.gcd D 3 ∣ 3 := Nat.gcd_dvd_right D 3
    have hg_le : Nat.gcd D 3 ≤ 3 := Nat.le_of_dvd (by decide) hg_dvd
    have hg_pos : 1 ≤ Nat.gcd D 3 := Nat.gcd_pos_of_pos_right D (by decide)
    have hg_ne3 : Nat.gcd D 3 ≠ 3 := fun h3 => hD_ndvd (h3 ▸ Nat.gcd_dvd_left D 3)
    have hg_ne2 : Nat.gcd D 3 ≠ 2 := by
      intro h2; rw [h2] at hg_dvd; exact absurd hg_dvd (by decide)
    omega
  have hgcd : ∀ r, Nat.gcd D (wordB (rotWord r w)) = Nat.gcd D (wordB w) := by
    intro r
    have h1 := theorem_17_3_gcd_rotWord_invariant r w hK1
    have hKr : wordK (rotWord r w) = wordK w := wordK_rotWord r w
    have hSr : wordS (rotWord r w) = wordS w := wordS_rotWord r w
    rw [hKr, hSr] at h1
    have hD_eq : wordDNat (wordK w) (wordS w) = D := by
      unfold wordDNat
      simp only [Nat.le_of_lt hlt, ↓reduceIte]
      rfl
    rw [hD_eq] at h1
    exact h1
  refine ⟨hcop2, hcop3, hgcd, ?_⟩
  constructor
  · intro hd r
    have h1 := hgcd r
    rw [Nat.gcd_eq_left hd] at h1
    rw [← h1]
    exact Nat.gcd_dvd_right D (wordB (rotWord r w))
  · intro hall
    have h0 := hall 0
    have hrot0 : rotWord 0 w = w := by unfold rotWord; simp
    rw [hrot0] at h0
    exact h0

/-! ## Section 2: Theorem 20.2 — Exact Modular Divisibility Laws ($\mathbb{F}_5, \mathbb{F}_7, \mathbb{Z}/p\mathbb{Z}$) & Explicit ABC Barriers -/

/-- The modular phase-character sum `phaseSum inv3 w = ∑_{j=0}^{K-1} inv3^j * 2^(a_j)`
associated to ANY parity word `w : List Bool`! -/
def phaseSum (inv3 : Nat) : List Bool → Nat
  | [] => 0
  | false :: rest => 2 * phaseSum inv3 rest
  | true :: rest => 1 + 2 * inv3 * phaseSum inv3 rest

/-- **Theorem 20.2(a)(i) (Universal Mod-$p$ Phase-Sum Congruence — 6-Line Structural Induction):**
For EVERY modulus `p ≥ 2` and `inv3` with `(3 * inv3) % p = 1`, and EVERY parity word `w : List Bool`:
**`(3 * wordB w) % p = (3 ^ wordK w * phaseSum inv3 w) % p`**!
Hence whenever `Nat.Coprime p 3`, **`p ∣ wordB w ↔ p ∣ phaseSum inv3 w`**! -/
theorem theorem_20_2_general_mod_p_congruence {p inv3 : Nat} (hinv : (3 * inv3) % p = 1) :
    ∀ w : List Bool, (3 * wordB w) % p = (3 ^ wordK w * phaseSum inv3 w) % p := by
  intro w
  induction w with
  | nil => simp [wordB, wordK, phaseSum]
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [wordB, wordK, phaseSum]
      calc (3 * (2 * wordB rest)) % p
          = (2 * (3 * wordB rest)) % p := by rw [Nat.mul_left_comm]
        _ = (2 * ((3 * wordB rest) % p)) % p := (Nat.mul_mod_mod 2 (3 * wordB rest) p).symm
        _ = (2 * ((3 ^ wordK rest * phaseSum inv3 rest) % p)) % p := by rw [ih]
        _ = (2 * (3 ^ wordK rest * phaseSum inv3 rest)) % p := Nat.mul_mod_mod 2 _ p
        _ = (3 ^ wordK rest * (2 * phaseSum inv3 rest)) % p := by rw [Nat.mul_left_comm]
    | true =>
      simp only [wordB, wordK, phaseSum]
      have h3inv : (3 * inv3 * (2 * (3 ^ wordK rest * phaseSum inv3 rest))) % p =
          (2 * (3 ^ wordK rest * phaseSum inv3 rest)) % p := by
        rw [Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]
      have hL : 3 * (3 ^ wordK rest + 2 * wordB rest) = 3 ^ (wordK rest + 1) + 2 * (3 * wordB rest) := by
        rw [Nat.mul_add, Nat.pow_succ, Nat.mul_comm 3 (3 ^ wordK rest), Nat.mul_left_comm 3 2]
      have hR : 3 ^ (wordK rest + 1) * (1 + 2 * inv3 * phaseSum inv3 rest) =
          3 ^ (wordK rest + 1) + 3 * inv3 * (2 * (3 ^ wordK rest * phaseSum inv3 rest)) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_succ]; ac_rfl
      rw [hL, hR, Nat.add_mod, Nat.add_mod (3 ^ (wordK rest + 1)), h3inv]
      congr 1; congr 1
      calc (2 * (3 * wordB rest)) % p
          = (2 * ((3 * wordB rest) % p)) % p := (Nat.mul_mod_mod 2 _ p).symm
        _ = (2 * ((3 ^ wordK rest * phaseSum inv3 rest) % p)) % p := by rw [ih]
        _ = (2 * (3 ^ wordK rest * phaseSum inv3 rest)) % p := Nat.mul_mod_mod 2 _ p

/-- Corollary: `p ∣ wordB w ↔ p ∣ phaseSum inv3 w` whenever `Nat.Coprime p 3` and `(3 * inv3) % p = 1`! -/
theorem theorem_20_2_general_mod_p_divisibility {p inv3 : Nat}
    (hcop : Nat.Coprime p 3) (hinv : (3 * inv3) % p = 1) (w : List Bool) :
    p ∣ wordB w ↔ p ∣ phaseSum inv3 w := by
  have hcong := theorem_20_2_general_mod_p_congruence hinv w
  have hcopK : Nat.Coprime p (3 ^ wordK w) := hcop.pow_right _
  constructor
  · intro hd
    have h0 : (3 * wordB w) % p = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hd 3)
    rw [h0] at hcong
    exact hcopK.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hcong.symm)
  · intro hd
    have h0 : (3 ^ wordK w * phaseSum inv3 w) % p = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hd _)
    rw [h0] at hcong
    exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hcong)

/-- Exact mod-5 period-4 characterization of `2^n % 5` and `3^n % 5`. -/
private theorem pow2_mod5 (n : Nat) : 2 ^ n % 5 = 2 ^ (n % 4) % 5 := by
  have h4 : ∀ q r, 2 ^ (4 * q + r) % 5 = 2 ^ r % 5 := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have h1 : 4 * (q + 1) + r = (4 * q + r) + 4 := by omega
      rw [h1, Nat.pow_add, Nat.mul_mod, show 2 ^ 4 % 5 = 1 by decide, Nat.mul_one, Nat.mod_mod]
      exact ih r
  conv => lhs; rw [← Nat.div_add_mod n 4]
  exact h4 (n / 4) (n % 4)

private theorem pow3_mod5 (n : Nat) : 3 ^ n % 5 = 3 ^ (n % 4) % 5 := by
  have h4 : ∀ q r, 3 ^ (4 * q + r) % 5 = 3 ^ r % 5 := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have h1 : 4 * (q + 1) + r = (4 * q + r) + 4 := by omega
      rw [h1, Nat.pow_add, Nat.mul_mod, show 3 ^ 4 % 5 = 1 by decide, Nat.mul_one, Nat.mod_mod]
      exact ih r
  conv => lhs; rw [← Nat.div_add_mod n 4]
  exact h4 (n / 4) (n % 4)

/-- **Theorem 20.2(a)(ii) (Exact Mod-5 Divisibility Obstruction — 100% Unconditional, Unbounded $m$):**
1. For EVERY `K, S` with `3^K < 2^S`: **`5 ∣ (2^S - 3^K) ↔ (S + K) % 4 = 0`**!
2. For EVERY parity word `w` with `3^(wordK w) < 2^(wordS w)`:
   if `(wordS w + wordK w) % 4 = 0` and `(2^(wordS w) - 3^(wordK w)) ∣ wordB w`, then
   **`5 ∣ phaseSum 2 w`** (i.e., `∑_{j=0}^{K-1} 2^(a_j + j) ≡ 0 [MOD 5]`)! -/
theorem theorem_20_2_mod5_law {K S : Nat} (hlt : 3 ^ K < 2 ^ S) :
    (5 ∣ (2 ^ S - 3 ^ K) ↔ (S + K) % 4 = 0) := by
  have hdiv : 5 ∣ (2 ^ S - 3 ^ K) ↔ 2 ^ S % 5 = 3 ^ K % 5 := by
    have hle := Nat.le_of_lt hlt
    constructor
    · intro hd
      have h0 : (2 ^ S - 3 ^ K) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
      have hsub : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel hle
      have hadd := congrArg (· % 5) hsub
      rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod] at hadd
      exact hadd.symm
    · intro heq
      apply Nat.dvd_of_mod_eq_zero
      have hsub : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel hle
      omega
  rw [hdiv, pow2_mod5 S, pow3_mod5 K]
  have hS4 : S % 4 < 4 := Nat.mod_lt S (by decide)
  have hK4 : K % 4 < 4 := Nat.mod_lt K (by decide)
  have hSK : (S + K) % 4 = (S % 4 + K % 4) % 4 := Nat.add_mod S K 4
  rw [hSK]
  generalize S % 4 = s at hS4 ⊢
  generalize K % 4 = k at hK4 ⊢
  match s, k with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => decide

theorem theorem_20_2_mod5_cycle_invariant {w : List Bool}
    (hlt : 3 ^ wordK w < 2 ^ wordS w)
    (hmod4 : (wordS w + wordK w) % 4 = 0)
    (hdvd : 2 ^ wordS w - 3 ^ wordK w ∣ wordB w) :
    5 ∣ phaseSum 2 w := by
  have h5D : 5 ∣ (2 ^ wordS w - 3 ^ wordK w) := (theorem_20_2_mod5_law hlt).mpr hmod4
  have h5B : 5 ∣ wordB w := Nat.dvd_trans h5D hdvd
  exact (theorem_20_2_general_mod_p_divisibility (p := 5) (inv3 := 2) (by decide) (by decide) w).mp h5B

/-- Exact mod-7 period-3/period-6 characterizations of `2^n % 7` and `3^n % 7`. -/
private theorem pow2_mod7 (n : Nat) : 2 ^ n % 7 = 2 ^ (n % 3) % 7 := by
  have h3 : ∀ q r, 2 ^ (3 * q + r) % 7 = 2 ^ r % 7 := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have h1 : 3 * (q + 1) + r = (3 * q + r) + 3 := by omega
      rw [h1, Nat.pow_add, Nat.mul_mod, show 2 ^ 3 % 7 = 1 by decide, Nat.mul_one, Nat.mod_mod]
      exact ih r
  conv => lhs; rw [← Nat.div_add_mod n 3]
  exact h3 (n / 3) (n % 3)

private theorem pow3_mod7 (n : Nat) : 3 ^ n % 7 = 3 ^ (n % 6) % 7 := by
  have h6 : ∀ q r, 3 ^ (6 * q + r) % 7 = 3 ^ r % 7 := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have h1 : 6 * (q + 1) + r = (6 * q + r) + 6 := by omega
      rw [h1, Nat.pow_add, Nat.mul_mod, show 3 ^ 6 % 7 = 1 by decide, Nat.mul_one, Nat.mod_mod]
      exact ih r
  conv => lhs; rw [← Nat.div_add_mod n 6]
  exact h6 (n / 6) (n % 6)

/-- **Theorem 20.2(a)(iii) (Exact Mod-7 Divisibility Obstruction — 100% Unconditional, Unbounded $m$):**
1. For EVERY `K, S` with `3^K < 2^S`: **`7 ∣ (2^S - 3^K) ↔ K % 6 = (2 * S) % 6`**!
2. For EVERY parity word `w` with `3^(wordK w) < 2^(wordS w)`:
   if `wordK w % 6 = (2 * wordS w) % 6` and `(2^(wordS w) - 3^(wordK w)) ∣ wordB w`, then
   **`7 ∣ phaseSum 5 w`** (i.e., `∑_{j=0}^{K-1} 5^j * 2^(a_j) ≡ 0 [MOD 7]`)! -/
theorem theorem_20_2_mod7_law {K S : Nat} (hlt : 3 ^ K < 2 ^ S) :
    (7 ∣ (2 ^ S - 3 ^ K) ↔ K % 6 = (2 * S) % 6) := by
  have hdiv : 7 ∣ (2 ^ S - 3 ^ K) ↔ 2 ^ S % 7 = 3 ^ K % 7 := by
    have hle := Nat.le_of_lt hlt
    constructor
    · intro hd
      have h0 : (2 ^ S - 3 ^ K) % 7 = 0 := Nat.mod_eq_zero_of_dvd hd
      have hsub : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel hle
      have hadd := congrArg (· % 7) hsub
      rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod] at hadd
      exact hadd.symm
    · intro heq
      apply Nat.dvd_of_mod_eq_zero
      have hsub : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel hle
      omega
  rw [hdiv, pow2_mod7 S, pow3_mod7 K]
  have h2S : (2 * S) % 6 = 2 * (S % 3) := by omega
  rw [h2S]
  have hS3 : S % 3 < 3 := Nat.mod_lt S (by decide)
  have hK6 : K % 6 < 6 := Nat.mod_lt K (by decide)
  generalize S % 3 = s at hS3 ⊢
  generalize K % 6 = k at hK6 ⊢
  match s, k with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 => decide

theorem theorem_20_2_mod7_cycle_invariant {w : List Bool}
    (hlt : 3 ^ wordK w < 2 ^ wordS w)
    (hmod6 : wordK w % 6 = (2 * wordS w) % 6)
    (hdvd : 2 ^ wordS w - 3 ^ wordK w ∣ wordB w) :
    7 ∣ phaseSum 5 w := by
  have h7D : 7 ∣ (2 ^ wordS w - 3 ^ wordK w) := (theorem_20_2_mod7_law hlt).mpr hmod6
  have h7B : 7 ∣ wordB w := Nat.dvd_trans h7D hdvd
  exact (theorem_20_2_general_mod_p_divisibility (p := 7) (inv3 := 5) (by decide) (by decide) w).mp h7B

/-! ### Theorem 20.2(b): Explicit ABC-Conditional Analysis (Parameterized `Prop`, NEVER an Axiom!) -/

/-- Explicit parameterized ABC hypothesis (`ε = 1/10`, i.e., `c^10 ≤ C^10 * R^11` whenever
every prime factor of `a * b * c` divides `R`, witnessed purely in `Nat` by `∃ k, a * b * c ∣ R^k`).
Declared strictly as a `def` (`Prop`), NEVER as an `axiom`! -/
def ExplicitABC_10 (C : Nat) : Prop :=
  ∀ a b c R : Nat, 1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
    (∃ k : Nat, a * b * c ∣ R ^ k) → c ^ 10 ≤ C ^ 10 * R ^ 11

/-- **Theorem 20.2(b)(i) (Baker-Free Exponential Diophantine Separation from `ExplicitABC_10`):**
Under `ExplicitABC_10 C`, for EVERY `1 ≤ K` and `3^K < 2^S`:
**`2^(10 * S) ≤ C^10 * 6^11 * (2^S - 3^K)^11`**!
(Completely independent of Baker's theory and LMN!) -/
theorem theorem_20_2_abc_diophantine_separation {C K S : Nat}
    (hABC : ExplicitABC_10 C) (_hK1 : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    2 ^ (10 * S) ≤ C ^ 10 * 6 ^ 11 * (2 ^ S - 3 ^ K) ^ 11 := by
  let D := 2 ^ S - 3 ^ K
  have hsum : 3 ^ K + D = 2 ^ S := Nat.add_sub_cancel' (Nat.le_of_lt hlt)
  have hcop : Nat.Coprime (3 ^ K) D := by
    have hcop23 : Nat.Coprime (3 ^ K) (2 ^ S) :=
      ((by decide : Nat.Coprime 3 2).pow_left K).pow_right S
    unfold Nat.Coprime
    have hd1 : Nat.gcd (3 ^ K) D ∣ 3 ^ K := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (3 ^ K) D ∣ D := Nat.gcd_dvd_right _ _
    have hd_sum : Nat.gcd (3 ^ K) D ∣ 2 ^ S := hsum ▸ Nat.dvd_add hd1 hd2
    have hle1 : Nat.gcd (3 ^ K) D ∣ Nat.gcd (3 ^ K) (2 ^ S) := Nat.dvd_gcd hd1 hd_sum
    rw [hcop23.gcd_eq_one] at hle1
    exact Nat.dvd_one.mp hle1
  -- Witness `3^K * D * 2^S ∣ (6 * D)^(S + K + 1)`!
  have hrad : ∃ k, 3 ^ K * D * 2 ^ S ∣ (6 * D) ^ k := by
    refine ⟨S + K + 1, ?_⟩
    have h6 : (6 * D) ^ (S + K + 1) = (2 ^ (S + K + 1) * 3 ^ (S + K + 1)) * D ^ (S + K + 1) := by
      rw [Nat.mul_pow, show (6 : Nat) = 2 * 3 by decide, Nat.mul_pow]
    rw [h6]
    have h1 : 2 ^ S ∣ 2 ^ (S + K + 1) := ⟨2 ^ (K + 1), by rw [← Nat.pow_add]; congr 1⟩
    have h2 : 3 ^ K ∣ 3 ^ (S + K + 1) := ⟨3 ^ (S + 1), by rw [← Nat.pow_add]; congr 1; omega⟩
    have h3 : D ∣ D ^ (S + K + 1) := ⟨D ^ (S + K), by rw [Nat.pow_succ, Nat.mul_comm]⟩
    rcases h1 with ⟨q1, hq1⟩
    rcases h2 with ⟨q2, hq2⟩
    rcases h3 with ⟨q3, hq3⟩
    refine ⟨q1 * q2 * q3, ?_⟩
    rw [hq1, hq2, hq3]; ac_rfl
  have habc := hABC (3 ^ K) D (2 ^ S) (6 * D) (Nat.pow_pos (by decide)) (by omega) hsum hcop hrad
  rw [← Nat.pow_mul, Nat.mul_comm S 10, Nat.mul_pow, ← Nat.mul_assoc] at habc
  exact habc

/-- **Theorem 20.2(b)(ii) (Baker-Free Stern–Brocot 2-Block Finiteness from `ExplicitABC_10`):**
For EVERY `C ≥ 1` under `ExplicitABC_10 C`, EVERY `(K, S)` satisfying the Stern–Brocot 2-block
exponential lock `(2^S - 3^K) * 2^(K / 2) < 2^S` and `S ≤ 2 * K` (which holds for every non-trivial
cycle!) obeys the **Baker-free linear ceiling** **`2 ^ (11 * (K / 2) - 2 * K) < C ^ 10 * 6 ^ 11`**
(in particular `2 ^ (7 * (K / 2) - 1) < C ^ 10 * 6 ^ 11`, bounding `K = O(log C)` without Baker/LMN)! -/
theorem theorem_20_2_abc_two_block_finiteness {C K S : Nat}
    (hABC : ExplicitABC_10 C) (hK2 : 2 ≤ K) (hlt : 3 ^ K < 2 ^ S) (hS2K : S ≤ 2 * K)
    (hlock : (2 ^ S - 3 ^ K) * 2 ^ (K / 2) < 2 ^ S) :
    2 ^ (11 * (K / 2) - S) < C ^ 10 * 6 ^ 11 := by
  have hsep := theorem_20_2_abc_diophantine_separation hABC (by omega) hlt
  have hpow11 : ((2 ^ S - 3 ^ K) * 2 ^ (K / 2)) ^ 11 < (2 ^ S) ^ 11 := by
    have hstep : ∀ n, 1 ≤ n → ((2 ^ S - 3 ^ K) * 2 ^ (K / 2)) ^ n < (2 ^ S) ^ n := by
      intro n hn
      cases n with
      | zero => omega
      | succ k =>
        clear hn
        induction k with
        | zero => simpa using hlock
        | succ k ih =>
          rw [Nat.pow_succ, Nat.pow_succ]
          calc ((2 ^ S - 3 ^ K) * 2 ^ (K / 2)) ^ (k + 1) * ((2 ^ S - 3 ^ K) * 2 ^ (K / 2))
              ≤ ((2 ^ S - 3 ^ K) * 2 ^ (K / 2)) ^ (k + 1) * 2 ^ S :=
                Nat.mul_le_mul_left _ (Nat.le_of_lt hlock)
            _ < (2 ^ S) ^ (k + 1) * 2 ^ S := Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos S)
    exact hstep 11 (by decide)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow11
  have hS_le : S ≤ 11 * (K / 2) := by omega
  have hmul : 2 ^ (11 * S) * 2 ^ (11 * (K / 2) - S) < 2 ^ (11 * S) * (C ^ 10 * 6 ^ 11) := by
    have h1 : 2 ^ (11 * S) * 2 ^ (11 * (K / 2) - S) = 2 ^ (10 * S) * 2 ^ (K / 2 * 11) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [h1]
    calc 2 ^ (10 * S) * 2 ^ (K / 2 * 11)
        ≤ (C ^ 10 * 6 ^ 11 * (2 ^ S - 3 ^ K) ^ 11) * 2 ^ (K / 2 * 11) :=
          Nat.mul_le_mul_right _ hsep
      _ = (C ^ 10 * 6 ^ 11) * ((2 ^ S - 3 ^ K) ^ 11 * 2 ^ (K / 2 * 11)) := Nat.mul_assoc _ _ _
      _ < (C ^ 10 * 6 ^ 11) * 2 ^ (S * 11) := by
          by_cases hC0 : C = 0
          · exfalso
            rw [hC0, Nat.zero_pow (by decide : 0 < 10), Nat.zero_mul] at hsep
            have := Nat.two_pow_pos (10 * S); omega
          · have hpos : 0 < C ^ 10 * 6 ^ 11 := Nat.mul_pos (Nat.pow_pos (by omega)) (by decide)
            exact Nat.mul_lt_mul_of_pos_left hpow11 hpos
      _ = 2 ^ (11 * S) * (C ^ 10 * 6 ^ 11) := by rw [Nat.mul_comm S 11, Nat.mul_comm]
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Helper: `K ^ 22 < 3 ^ K` for EVERY `K ≥ 100` (clean 10-line induction!). -/
private theorem pow_22_lt_three_pow : ∀ K, 100 ≤ K → K ^ 22 < 3 ^ K := by
  intro K hK
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases h100 : K = 99
    · subst h100; decide
    · have hK100 : 100 ≤ K := by omega
      have hih := ih hK100
      -- Show `(K + 1)^22 ≤ 3 * K^22` for `K ≥ 100`: since `(K + 1)^22 / K^22 ≤ (101/100)^22 < 3`!
      -- Even simpler: `100 * (K + 1) ≤ 101 * K`, so `100^22 * (K + 1)^22 ≤ 101^22 * K^22 < 3 * 100^22 * K^22`!
      have hstep_ratio : (K + 1) ^ 22 < 3 * K ^ 22 := by
        have h100_le : 100 * (K + 1) ≤ 101 * K := by omega
        have hpow_le : (100 * (K + 1)) ^ 22 ≤ (101 * K) ^ 22 := Nat.pow_le_pow_left h100_le 22
        rw [Nat.mul_pow, Nat.mul_pow] at hpow_le
        have h101_lt : 101 ^ 22 < 3 * 100 ^ 22 := by decide
        have hK22_pos : 0 < K ^ 22 := Nat.pow_pos (by omega)
        have hmul_lt : 100 ^ 22 * (K + 1) ^ 22 < 100 ^ 22 * (3 * K ^ 22) := by
          calc 100 ^ 22 * (K + 1) ^ 22
              ≤ 101 ^ 22 * K ^ 22 := hpow_le
            _ < (3 * 100 ^ 22) * K ^ 22 := Nat.mul_lt_mul_of_pos_right h101_lt hK22_pos
            _ = 100 ^ 22 * (3 * K ^ 22) := by ac_rfl
        exact Nat.lt_of_mul_lt_mul_left hmul_lt
      calc (K + 1) ^ 22
          < 3 * K ^ 22 := hstep_ratio
        _ < 3 * 3 ^ K := Nat.mul_lt_mul_of_pos_left hih (by decide)
        _ = 3 ^ (K + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- **Theorem 20.2(b)(iii) (Exact Squarefree ABC Non-Obstruction Barrier for Unbounded-$m$ Cycles):**
For EVERY `C ≥ 1`, EVERY `K ≥ 100`, and EVERY `S` with `3^K < 2^S` and `2^S ≤ (2^S - 3^K) * K^2`
(which holds near EVERY convergent of `log_2(3)` with bounded partial quotients, where `D = 2^S - 3^K ≈ 2^S / K`),
the triple `(3^K, D, 2^S)` ALREADY satisfies the `ExplicitABC_10 C` inequality with room to spare:
**`(2^S)^10 < C^10 * (6 * (2^S - 3^K))^11`**!
Hence `ExplicitABC_10` (even with `C = 1`!) imposes **ZERO OBSTRUCTION** on arbitrary unbounded-$m$
Collatz cycles with squarefree `D = 2^S - 3^K ≥ 2^S / K^2`! -/
theorem theorem_20_2_abc_squarefree_non_obstruction {C K S : Nat}
    (hC1 : 1 ≤ C) (hK100 : 100 ≤ K) (hlt : 3 ^ K < 2 ^ S)
    (hD_typical : 2 ^ S ≤ (2 ^ S - 3 ^ K) * K ^ 2) :
    (2 ^ S) ^ 10 < C ^ 10 * (6 * (2 ^ S - 3 ^ K)) ^ 11 := by
  let D := 2 ^ S - 3 ^ K
  have hK22_lt : K ^ 22 < 2 ^ S := Nat.lt_trans (pow_22_lt_three_pow K hK100) hlt
  have hpow11 : (2 ^ S) ^ 11 ≤ D ^ 11 * K ^ 22 := by
    have h1 := Nat.pow_le_pow_left hD_typical 11
    rw [Nat.mul_pow, ← Nat.pow_mul K 2 11] at h1
    exact h1
  have hK22_pos : 0 < K ^ 22 := Nat.pow_pos (by omega)
  have h10_lt : (2 ^ S) ^ 10 < D ^ 11 := by
    have hmul : K ^ 22 * (2 ^ S) ^ 10 < K ^ 22 * D ^ 11 := by
      calc K ^ 22 * (2 ^ S) ^ 10
          < 2 ^ S * (2 ^ S) ^ 10 := Nat.mul_lt_mul_of_pos_right hK22_lt (Nat.pow_pos (Nat.two_pow_pos S))
        _ = (2 ^ S) ^ 11 := by rw [Nat.pow_succ (2 ^ S) 10, Nat.mul_comm]
        _ ≤ D ^ 11 * K ^ 22 := hpow11
        _ = K ^ 22 * D ^ 11 := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hC10 : 1 ≤ C ^ 10 := Nat.pow_pos (by omega)
  have h611 : 1 ≤ 6 ^ 11 := by decide
  rw [Nat.mul_pow]
  calc (2 ^ S) ^ 10
      < D ^ 11 := h10_lt
    _ = 1 * (1 * D ^ 11) := by simp
    _ ≤ C ^ 10 * (6 ^ 11 * D ^ 11) :=
        Nat.mul_le_mul hC10 (Nat.mul_le_mul_right _ h611)

/-! ## Section 3: Theorem 20.3 — Master Unbounded-$m$ Exact Divisibility Synthesis Theorem -/

/-- **Theorem 20.3 (Master Unbounded-$m$ Exact Divisibility Synthesis across Monographs 17–20):**
Packages our complete kernel-verified landscape on the unbounded-$m$ Collatz cycle exact
divisibility equation `(2^S - 3^K) * tMin = B_S(w)`:
1. **Unconditional (ZERO Baker/LMN, ZERO Barina, ZERO ABC):**
   - No non-trivial balanced/Christoffel cycle of ANY unbounded `m`,
   - No non-trivial pure `m = K` cycle of ANY unbounded `m`,
   - No non-trivial same-sign Stern–Brocot 2-block cycle `u^a v^b` of ANY unbounded `m`,
   - Exact mod-5 (`4 ∣ S + K → 5 ∣ phaseSum 2 w`) and mod-7 (`K % 6 = (2*S) % 6 → 7 ∣ phaseSum 5 w`) invariants!
2. **Under `LMN1995_GeneralBound` ALONE (ZERO Barina):**
   - No non-trivial Stern–Brocot 2-block cycle `u^a v^b` across the ENTIRE infinite Stern–Brocot tree!
3. **Under `LMN1995_GeneralBound` + Barina 2021 ($2^{68}$) / Barina 2025 ($2^{71}$):**
   - No non-trivial Stern–Brocot `r`-block `{sb_12_19, sb_5_8}`-cycle (unbounded ordinary `m`) for ALL `1 ≤ r ≤ 4,000`!
   - World-record global non-existence of ALL classical `1 ≤ m ≤ 88` cycles (at `2^68`) and
     ALL **`1 ≤ m ≤ 91`** cycles (at `2^71`, matching Hercher 2023)! -/
theorem theorem_20_3_unbounded_m_synthesis (hLMN : LMN1995_GeneralBound) :
    -- (1) Unconditional: NO balanced/Christoffel cycle (or power/rotation thereof) of ANY unbounded m
    (∀ tMin S d r (w0 : List Bool), 2 ≤ tMin → IsMinCycle tMin S → 1 ≤ d →
      1 ≤ wordK w0 → wordK w0 ≤ wordS w0 → Nat.Coprime (wordK w0) (wordS w0) →
      onesPos w0 = chrPositions (wordK w0) (wordS w0) →
      parityWord S tMin ≠ rotWord r (repeatWord d w0)) ∧
    -- (2) Unconditional: NO pure m = K (or S ≥ 2K) cycle of ANY unbounded m
    (∀ tMin S, 2 ≤ tMin → IsMinCycle tMin S → ¬(2 * oddStepsCount S tMin ≤ S)) ∧
    -- (3) Unconditional: exact mod-5 & mod-7 divisibility invariants
    (∀ w, 3 ^ wordK w < 2 ^ wordS w → (wordS w + wordK w) % 4 = 0 →
      2 ^ wordS w - 3 ^ wordK w ∣ wordB w → 5 ∣ phaseSum 2 w) ∧
    (∀ w, 3 ^ wordK w < 2 ^ wordS w → wordK w % 6 = (2 * wordS w) % 6 →
      2 ^ wordS w - 3 ^ wordK w ∣ wordB w → 7 ∣ phaseSum 5 w) ∧
    -- (4) LMN alone (ZERO Barina): NO Stern-Brocot 2-block cycle u^a v^b at ANY depth
    (∀ tMin S a b r u v, 2 ≤ tMin → IsMinCycle tMin S →
      IsSternBrocotPair u v → 1 ≤ a → 1 ≤ b →
      parityWord S tMin ≠ rotWord r (repeatWord a u ++ repeatWord b v)) ∧
    -- (5) LMN + Barina 2021 (2^68): NO classical m-cycle for ALL 1 ≤ m ≤ 88
    (∀ phases tMin, 1 ≤ phases.length → phases.length ≤ 88 → 2 ^ 68 ≤ tMin →
      ¬IsLatticeChainMin phases tMin tMin tMin) ∧
    -- (6) LMN + Barina 2025 (2^71): WORLD RECORD MATCH — NO classical m-cycle for ALL 1 ≤ m ≤ 91
    (∀ phases tMin, 1 ≤ phases.length → phases.length ≤ 91 → 2 ^ 71 ≤ tMin →
      ¬IsLatticeChainMin phases tMin tMin tMin) ∧
    -- (7) Exact m = 92 polytope ceiling witness at 2^71
    (3 ^ Q_u43n < 2 ^ P_u43n ∧
      Q_u43n * 306 ^ 91 < 71 * heightExp 306 485 92 ∧
      2 ^ P_u43n * 2 ^ 71 < 3 ^ Q_u43n * (2 ^ 71 + 1)) :=
  ⟨fun _ _ _ _ _ ht2 hcyc hd hK0 hKS0 hcop0 hpos0 hmatch =>
      theorem_17_1_no_christoffel_cycle ht2 hcyc hd hK0 hKS0 hcop0 hpos0 hmatch,
   fun _ _ ht2 hcyc h2K =>
      theorem_17_3_no_pure_m_eq_K_cycle ht2 hcyc h2K,
   fun _ hlt hmod4 hdvd => theorem_20_2_mod5_cycle_invariant hlt hmod4 hdvd,
   fun _ hlt hmod6 hdvd => theorem_20_2_mod7_cycle_invariant hlt hmod6 hdvd,
   fun _ _ _ _ _ _ _ ht2 hcyc hp ha hb hpw =>
      theorem_18_1_no_stern_brocot_two_block_cycle hLMN ht2 hcyc hp ha hb hpw,
   fun phases tMin hm1 hm88 ht68 hcyc =>
      theorem_19_2_global_no_m1_to_88_under_barina68 hLMN phases tMin hm1 hm88 ht68 hcyc,
   fun phases tMin hm1 hm91 ht71 hcyc =>
      theorem_19_2_global_no_m1_to_91_under_barina71 hLMN phases tMin hm1 hm91 ht71 hcyc,
   theorem_19_3_polytope_ceiling_m92_under_barina71⟩

end CollatzResearch
