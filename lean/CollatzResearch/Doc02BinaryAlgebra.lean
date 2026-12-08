import CollatzResearch.Basic

/-!
# Monograph 2: Binary Block Expansion & Carry Algebra for `3x`

Formal Lean 4 proofs of Theorems 2.1, 2.2, 2.3 and the parallel bitwise carry synthesis
for `3x` from `docs/02-binary-carry-algebra.md`.
-/

namespace CollatzResearch

/-- Integer value of a contiguous binary block of `n` ones starting at bit `k`:
`G(k, n) = 2^(k + n) - 2^k`. -/
def blockVal (k n : Nat) : Nat :=
  2 ^ (k + n) - 2 ^ k

/-- Closed-form isolated `3G(k, n)` expansion bit pattern from Theorem 2.1. -/
def expandBlock (k n : Nat) : Nat :=
  if n = 0 then 0
  else if n = 1 then 2 ^ (k + 1) + 2 ^ k
  else 2 ^ (k + n + 1) + (2 ^ (k + n) - 2 ^ (k + 2)) + 2 ^ k

theorem blockVal_eq_mul_pow_two (k n : Nat) :
    blockVal k n = (2 ^ n - 1) * 2 ^ k := by
  unfold blockVal
  rw [Nat.sub_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]

theorem three_mul_blockVal (k n : Nat) :
    3 * blockVal k n = (3 * (2 ^ n - 1)) * 2 ^ k := by
  rw [blockVal_eq_mul_pow_two, Nat.mul_assoc]

/-- **Theorem 2.1(1) (Isolated Singleton Block Expansion):**
For `n = 1`, `3 * G(k, 1) = 2^(k + 1) + 2^k` and `popcount(3 * G(k, 1)) = 2`. -/
theorem theorem_2_1_singleton (k : Nat) :
    3 * blockVal k 1 = 2 ^ (k + 1) + 2 ^ k ∧ popcount (3 * blockVal k 1) = 2 := by
  have hb : blockVal k 1 = 2 ^ k := by
    unfold blockVal; rw [Nat.pow_succ]; omega
  rw [hb]
  have hval : 3 * 2 ^ k = 2 ^ (k + 1) + 2 ^ k := by rw [Nat.pow_succ]; omega
  refine ⟨hval, ?_⟩
  rw [popcount_mul_pow_two]
  have h3 : (3 : Nat) = 2 ^ 2 - 1 := by decide
  rw [h3, popcount_repunit]

/-- **Theorem 2.1(2) (Isolated Multi-Bit Block Expansion):**
For `n ≥ 2`, `3 * G(k, n) = 2^(k + n + 1) + (2^(k + n) - 2^(k + 2)) + 2^k`,
preserving Hamming weight strictly: `popcount(3 * G(k, n)) = n = popcount(G(k, n))`. -/
theorem theorem_2_1_multibit (k n : Nat) (hn : 2 ≤ n) :
    3 * blockVal k n = 2 ^ (k + n + 1) + (2 ^ (k + n) - 2 ^ (k + 2)) + 2 ^ k ∧
    popcount (3 * blockVal k n) = n ∧
    popcount (blockVal k n) = n := by
  have hle1 : 2 ^ k ≤ 2 ^ (k + n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hle2 : 2 ^ (k + 2) ≤ 2 ^ (k + n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hval : 3 * blockVal k n = 2 ^ (k + n + 1) + (2 ^ (k + n) - 2 ^ (k + 2)) + 2 ^ k := by
    unfold blockVal
    have hpow1 : 2 ^ (k + n + 1) = 2 * 2 ^ (k + n) := by rw [Nat.pow_succ]; omega
    have hpow2 : 2 ^ (k + 2) = 4 * 2 ^ k := by
      rw [Nat.pow_add]; simp [Nat.mul_comm]
    omega
  have hpop_block : popcount (blockVal k n) = n := by
    rw [blockVal_eq_mul_pow_two, popcount_mul_pow_two, popcount_repunit]
  have hpop_3 : popcount (3 * blockVal k n) = n := by
    rw [three_mul_blockVal, popcount_mul_pow_two]
    have h2n : 2 ^ n = 4 * 2 ^ (n - 2) := by
      have hne : n = (n - 2) + 2 := by omega
      calc 2 ^ n = 2 ^ ((n - 2) + 2) := by rw [← hne]
        _ = 2 ^ (n - 2) * 2 ^ 2 := Nat.pow_add 2 (n - 2) 2
        _ = 4 * 2 ^ (n - 2) := Nat.mul_comm _ _
    have h2n1 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      have hne : n - 1 = (n - 2) + 1 := by omega
      calc 2 ^ (n - 1) = 2 ^ ((n - 2) + 1) := by rw [← hne]
        _ = 2 ^ (n - 2) * 2 := Nat.pow_succ 2 (n - 2)
        _ = 2 * 2 ^ (n - 2) := Nat.mul_comm _ _
    have hpos : 1 ≤ 2 ^ (n - 2) := Nat.two_pow_pos (n - 2)
    have hsplit : 3 * (2 ^ n - 1) = (2 ^ (n - 1) + (2 ^ (n - 2) - 1)) * 2 ^ 2 + 1 := by
      have : (2 : Nat) ^ 2 = 4 := by decide
      rw [this, h2n, h2n1]; omega
    rw [hsplit, popcount_disjoint_add 2 _ 1 (by decide)]
    have hinner : 2 ^ (n - 1) + (2 ^ (n - 2) - 1) = 1 * 2 ^ (n - 1) + (2 ^ (n - 2) - 1) := by
      omega
    rw [hinner]
    have hlt : 2 ^ (n - 2) - 1 < 2 ^ (n - 1) := by omega
    rw [popcount_disjoint_add (n - 1) 1 _ hlt, popcount_repunit]
    simp; omega
  exact ⟨hval, hpop_3, hpop_block⟩

theorem expandBlock_eq_three_mul (k n : Nat) : expandBlock k n = 3 * blockVal k n := by
  unfold expandBlock
  by_cases h0 : n = 0
  · subst h0; simp [blockVal]
  · by_cases h1 : n = 1
    · subst h1; simp [h0, (theorem_2_1_singleton k).1]
    · have hn : 2 ≤ n := by omega
      simp [h0, h1, (theorem_2_1_multibit k n hn).1]

/-- **Theorem 2.2(1) (Zero First-Order Carry Condition):**
If `nR = 1` or gap `g ≥ 2`, then `3 * G(kR, nR) < 2 ^ (kR + nR + g)`, so adjacent
expansions have strictly disjoint bit supports. -/
theorem theorem_2_2_no_carry {kR nR g : Nat} (hg : 1 ≤ g)
    (hno : nR = 1 ∨ 2 ≤ g) :
    3 * blockVal kR nR < 2 ^ (kR + nR + g) := by
  rcases hno with rfl | hg2
  · rw [(theorem_2_1_singleton kR).1]
    have ha : 2 ^ (kR + 1) = 2 * 2 ^ kR := by rw [Nat.pow_succ]; omega
    have hb : 2 ^ (kR + 1 + 1) = 4 * 2 ^ kR := by rw [Nat.pow_succ, ha]; omega
    have hpos := Nat.two_pow_pos kR
    have h2 : 2 ^ (kR + 1 + 1) ≤ 2 ^ (kR + 1 + g) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · unfold blockVal
    have hpos := Nat.two_pow_pos (kR + nR)
    have hle : 2 ^ kR ≤ 2 ^ (kR + nR) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsub : 2 ^ (kR + nR) - 2 ^ kR ≤ 2 ^ (kR + nR) := Nat.sub_le _ _
    have h1 : 3 * (2 ^ (kR + nR) - 2 ^ kR) < 4 * 2 ^ (kR + nR) := by omega
    have h2 : 4 * 2 ^ (kR + nR) = 2 ^ (kR + nR + 2) := by
      calc 4 * 2 ^ (kR + nR) = 2 ^ (kR + nR) * 2 ^ 2 := Nat.mul_comm _ _
        _ = 2 ^ (kR + nR + 2) := (Nat.pow_add 2 (kR + nR) 2).symm
    have h3 : 2 ^ (kR + nR + 2) ≤ 2 ^ (kR + nR + g) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- **Theorem 2.2(2) (Exact First-Order Carry Overlap):**
When `g = 1` and `nR ≥ 2`, both `3 * G(kR, nR)` and `3 * G(kL, nL)` (`kL = kR + nR + 1`)
place a `1`-bit at position `kL`, producing a first-order carry at bit `kL + 1`. -/
theorem theorem_2_2_carry_bit_present {kR nR : Nat} (hnR : 2 ≤ nR) :
    let kL := kR + nR + 1
    (3 * blockVal kR nR / 2 ^ kL) % 2 = 1 ∧
    ∀ nL ≥ 1, (3 * blockVal kL nL / 2 ^ kL) % 2 = 1 := by
  have hR := (theorem_2_1_multibit kR nR hnR).1
  refine ⟨?_, ?_⟩
  · have hlt : (2 ^ (kR + nR) - 2 ^ (kR + 2)) + 2 ^ kR < 2 ^ (kR + nR + 1) := by
      have h1 : 2 ^ (kR + nR + 1) = 2 * 2 ^ (kR + nR) := by rw [Nat.pow_succ]; omega
      have h2 : 2 ^ kR ≤ 2 ^ (kR + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ (kR + 2) ≤ 2 ^ (kR + nR) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 := Nat.two_pow_pos kR
      omega
    rw [hR, Nat.add_assoc]
    have hpos := Nat.two_pow_pos (kR + nR + 1)
    have hsum : 2 ^ (kR + nR + 1) + (2 ^ (kR + nR) - 2 ^ (kR + 2) + 2 ^ kR) =
        (2 ^ (kR + nR) - 2 ^ (kR + 2) + 2 ^ kR) + 1 * 2 ^ (kR + nR + 1) := by omega
    rw [hsum, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt]
  · intro nL hnL
    rw [three_mul_blockVal, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    have h2n : 2 ^ nL % 2 = 0 := by
      have : nL = (nL - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hpos := Nat.two_pow_pos nL
    omega

/-- **Theorem 2.3 (Second-Order Carry Absorption vs. Collision at Bit `kL + 1`):**
1. If `nL ≥ 2`, bit `kL + 1` of `3 * G(kL, nL)` is `0` (carry absorbed cleanly).
2. If `nL = 1`, bit `kL + 1` of `3 * G(kL, 1)` is `1` (carry collision emitting second-order carry). -/
theorem theorem_2_3_carry_absorption {kL nL : Nat} (hnL : 2 ≤ nL) :
    (3 * blockVal kL nL / 2 ^ (kL + 1)) % 2 = 0 := by
  rw [three_mul_blockVal, Nat.pow_succ, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (Nat.two_pow_pos kL)]
  have h4 : 2 ^ nL % 4 = 0 := by
    have hne : nL = (nL - 2) + 2 := by omega
    have hpow : 2 ^ nL = 2 ^ (nL - 2) * 4 := by
      calc 2 ^ nL = 2 ^ ((nL - 2) + 2) := by rw [← hne]
        _ = 2 ^ (nL - 2) * 2 ^ 2 := Nat.pow_add 2 (nL - 2) 2
        _ = 2 ^ (nL - 2) * 4 := rfl
    rw [hpow]; omega
  have hge : 4 ≤ 2 ^ nL := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ nL := Nat.pow_le_pow_right (by omega) hnL
  omega

theorem theorem_2_3_carry_collision (kL : Nat) :
    (3 * blockVal kL 1 / 2 ^ (kL + 1)) % 2 = 1 := by
  rw [(theorem_2_1_singleton kL).1]
  have hlt : 2 ^ kL < 2 ^ (kL + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos kL; omega
  have hpos := Nat.two_pow_pos (kL + 1)
  have hsum : 2 ^ (kL + 1) + 2 ^ kL = 2 ^ kL + 1 * 2 ^ (kL + 1) := by omega
  rw [hsum, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt]

private theorem xor_div2 (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_div_two, Nat.testBit_xor]

private theorem and_div2 (a b : Nat) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_div_two, Nat.testBit_and]

private theorem xor_mod2 (a b : Nat) : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
  have h := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero] at h
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hx : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hx with hx | hx <;>
    simp [ha, hb, hx] at h ⊢

private theorem and_mod2 (a b : Nat) : (a &&& b) % 2 = (a % 2) * (b % 2) := by
  have h := Nat.testBit_and a b 0
  simp only [Nat.testBit_zero] at h
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hx : (a &&& b) % 2 = 0 ∨ (a &&& b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hx with hx | hx <;>
    simp [ha, hb, hx] at h ⊢

/-- Fundamental bitwise addition identity underlying Section 5 parallel carry synthesis:
for all `a b : Nat`, `a + b = (a ^^^ b) + ((a &&& b) <<< 1)`. -/
theorem bitwise_add_eq_xor_plus_carry (a b : Nat) :
    a + b = (a ^^^ b) + ((a &&& b) <<< 1) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have hlt : a / 2 < a := by omega
      have hstep := ih (a / 2) hlt (b / 2)
      have hshl : ∀ x, x <<< 1 = 2 * x := fun x => by
        rw [Nat.shiftLeft_eq]; omega
      rw [hshl] at hstep ⊢
      have hxd := xor_div2 a b
      have hxm := xor_mod2 a b
      have had := and_div2 a b
      have ham := and_mod2 a b
      have ha_cases : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb_cases : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha_cases with ha0 | ha1 <;> rcases hb_cases with hb0 | hb1
      · simp only [ha0, hb0] at hxm ham; omega
      · simp only [ha0, hb1] at hxm ham; omega
      · simp only [ha1, hb0] at hxm ham; omega
      · simp only [ha1, hb1] at hxm ham; omega

/-- **Section 5 Parallel Second-Order Synthesis Identity:**
For any `partial_sum` and `carry`, defining `collision = partial_sum &&& carry`,
`second_sum = (partial_sum ||| carry) ^^^ collision`, and
`second_carry = (carry &&& collision) <<< 1`, we have
`second_sum + second_carry = partial_sum + carry`. -/
theorem parallel_second_order_synthesis (p c : Nat) :
    let col := p &&& c
    let secondSum := (p ||| c) ^^^ col
    let secondCarry := (c &&& col) <<< 1
    secondSum + secondCarry = p + c := by
  have h1 : (p ||| c) ^^^ (p &&& c) = p ^^^ c := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and]
    cases p.testBit i <;> cases c.testBit i <;> rfl
  have h2 : c &&& (p &&& c) = p &&& c := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and]
    cases p.testBit i <;> cases c.testBit i <;> rfl
  dsimp only
  rw [h1, h2, ← bitwise_add_eq_xor_plus_carry]

end CollatzResearch
