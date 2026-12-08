"""Comprehensive verification suite for every theorem in docs/01 through docs/05."""

from __future__ import annotations

import unittest

from collatz_research import (
    binomial_carry_trace,
    canonical_lattice_point,
    collatz_odd_orbit,
    collatz_odd_step,
    collatz_standard_orbit,
    collatz_standard_step,
    countdown_popcount_formula,
    decompose_blocks,
    decompose_unshifted_collatz,
    expand_isolated_block,
    first_collision_step,
    initial_decay_valuation,
    is_repunit,
    isolated_window_expected_ones,
    isolated_window_period,
    isolated_window_state,
    lattice_collapse_value,
    lattice_coordinates,
    lattice_countdown_path,
    lattice_step,
    lattice_value,
    naive_independent_decomposition,
    odd_matrix_coordinates,
    odd_matrix_value,
    periodic_carry_superposition,
    popcount,
    predict_carry_collisions,
    predict_first_order_carries,
    predict_pure_3s_rk,
    repunit_preimages,
    right_k,
    rk_breach_expected_ones,
    rk_countdown_wave_state,
    solve_repunit_diophantine,
    synthesize_3x,
    unshifted_collatz,
    v2,
)


class TestDoc01LatticePerspective(unittest.TestCase):
    """Verify Theorems 1.1, 1.2, 1.3 and the companion 2-adic odd-part matrix."""

    def test_theorem_1_1_lattice_coverage_and_canonical_parity(self) -> None:
        for t in range(0, 2000):
            coords = lattice_coordinates(t)
            m = v2(t + 1)
            self.assertEqual(len(coords), m + 1)
            for idx, pt in enumerate(coords):
                self.assertEqual(pt.x, idx)
                self.assertEqual(pt.value, t)
                if pt.x >= 1:
                    self.assertEqual(pt.value % 2, 1)
            canon = canonical_lattice_point(t)
            self.assertEqual(canon, coords[-1])
            self.assertEqual(canon.x, right_k(t))
            self.assertEqual(canon.y % 2, 0)

    def test_theorem_1_2_lattice_step_law(self) -> None:
        for x in range(1, 12):
            for y in range(0, 40):
                t = lattice_value(x, y)
                self.assertEqual(t % 2, 1)
                nxt_pt = lattice_step(canonical_lattice_point(t)) if y % 2 == 0 else lattice_step(
                    type(canonical_lattice_point(t))(x, y)
                )
                self.assertEqual(nxt_pt.value, (3 * t + 1) // 2)

    def test_theorem_1_3_iterated_lattice_collapse(self) -> None:
        for t in range(1, 500, 2):
            canon = canonical_lattice_point(t)
            path = lattice_countdown_path(t)
            self.assertEqual(len(path), canon.x + 1)
            self.assertEqual(path[-1].x, 0)
            h_val = lattice_collapse_value(canon.x, canon.y)
            self.assertEqual(path[-1].value, h_val)
            # Parity law: canonical y is even, so H(x, -y) is always even
            self.assertEqual(h_val % 2, 0)
            # Must match executing exactly 2*x standard Collatz steps (x odd, x even)
            cur = t
            for _ in range(2 * canon.x):
                cur = collatz_standard_step(cur)
            self.assertEqual(cur, h_val)

    def test_companion_odd_matrix_bijection(self) -> None:
        seen = set()
        for n in range(1, 5000):
            r, c = odd_matrix_coordinates(n)
            self.assertEqual(odd_matrix_value(r, c), n)
            self.assertNotIn((r, c), seen)
            seen.add((r, c))


class TestDoc02BinaryCarryAlgebra(unittest.TestCase):
    """Verify Theorems 2.1, 2.2, 2.3 and parallel bitwise synthesis of 3x."""

    def test_theorem_2_1_isolated_block_expansion(self) -> None:
        for start in range(0, 10):
            for length in range(1, 18):
                block_val = ((1 << length) - 1) << start
                expanded = expand_isolated_block(start, length)
                self.assertEqual(expanded, 3 * block_val)
                if length == 1:
                    self.assertEqual(popcount(expanded), 2)
                else:
                    self.assertEqual(popcount(expanded), length)

    def test_theorems_2_2_and_2_3_parallel_3x_synthesis(self) -> None:
        # Worked examples from docs/02 plus exhaustive check on [1, 10000]
        for x in [0b0011011101111101, 0b001011101, *range(1, 10_000)]:
            bd = synthesize_3x(x)
            self.assertEqual(bd.final_sum, 3 * x)

        # Verify direct structural carry prediction matches bitmask carry
        for x in range(1, 5000):
            bd = synthesize_3x(x)
            pred_carries = sum(1 << pos for pos in predict_first_order_carries(x))
            pred_collisions = sum(1 << pos for pos in predict_carry_collisions(x))
            self.assertEqual(bd.first_order_carry, pred_carries)
            self.assertEqual(bd.carry_collision, pred_collisions)


class TestDoc03StructuralDynamics(unittest.TestCase):
    """Verify Theorems 3.1 through 3.8."""

    def test_theorem_3_1_right_k_countdown(self) -> None:
        for x in range(3, 50_000, 2):
            rk = right_k(x)
            if rk >= 2:
                nxt, tz = collatz_odd_step(x)
                self.assertEqual(tz, 1)
                self.assertEqual(right_k(nxt), rk - 1)

    def test_theorem_3_2_alternating_annihilation(self) -> None:
        for n_ones in range(1, 30):
            x = ((1 << (2 * n_ones)) - 1) // 3
            nxt, tz = collatz_odd_step(x)
            self.assertEqual(nxt, 1)
            self.assertEqual(tz, 2 * n_ones)

    def test_theorem_3_3_rk1_division_law(self) -> None:
        for x in range(5, 30_000, 2):
            decomp = decompose_blocks(x)
            if decomp.rk != 1 or len(decomp.blocks) < 2:
                continue
            _, tz = collatz_odd_step(x)
            g1 = decomp.gaps[0]
            b2 = decomp.blocks[1][1]
            if g1 >= 2:
                self.assertEqual(tz, 2)
            elif g1 == 1 and b2 >= 2:
                self.assertEqual(tz, 3)
            else:
                self.assertGreaterEqual(tz, 4)

    def test_theorem_3_4_repunit_first_step(self) -> None:
        for k in range(2, 40):
            x = (1 << k) - 1
            nxt, tz = collatz_odd_step(x)
            self.assertEqual(tz, 1)
            self.assertEqual(nxt, 3 * (1 << (k - 1)) - 1)
            decomp = decompose_blocks(nxt)
            self.assertEqual(decomp.lengths, [k - 1, 1])
            self.assertEqual(list(decomp.gaps), [1])

    def test_theorem_3_6_repunit_odd_even_pairing(self) -> None:
        for k in range(3, 60, 2):
            x_odd = (1 << k) - 1
            x_even = (1 << (k + 1)) - 1
            orb_odd = collatz_odd_orbit(x_odd)
            orb_even = collatz_odd_orbit(x_even)
            # Identical total odd steps and identical state at step k + 1
            self.assertEqual(len(orb_odd), len(orb_even))
            expected_merge = (3 ** (k + 1) - 1) >> v2(3 ** (k + 1) - 1)
            self.assertEqual(orb_odd[k + 1][0], expected_merge)
            self.assertEqual(orb_even[k + 1][0], expected_merge)
            self.assertEqual(orb_odd[k + 1 :], orb_even[k + 1 :])

    def test_theorem_3_7_repunit_preimage_characterization(self) -> None:
        for k in range(1, 16):
            preimages = repunit_preimages(k, max_v=40)
            if k % 2 == 0:
                self.assertEqual(preimages, [])
                # Verify no odd preimage exists in small range
                target = (1 << k) - 1
                for v in range(1, 40):
                    self.assertNotEqual((target * (1 << v) - 1) % 3, 0)
            else:
                target = (1 << k) - 1
                self.assertGreater(len(preimages), 0)
                for v, x in preimages:
                    nxt, tz = collatz_odd_step(x)
                    self.assertEqual(nxt, target)
                    self.assertEqual(tz, v)
                    decomp = decompose_blocks(x)
                    # Every single block has length 1!
                    self.assertTrue(all(length == 1 for length in decomp.lengths))
                    if k > 1:
                        # Exactly one gap of length 2 and all remaining gaps of length 1
                        self.assertEqual(list(decomp.gaps).count(2), 1)
                        self.assertTrue(all(g in (1, 2) for g in decomp.gaps))

    def test_theorem_3_8_complete_2adic_alternation(self) -> None:
        for k in range(2, 14):
            val = (1 << k) - 1
            for s in range(1, 80):
                val *= 3
                actual_rk = right_k(val)
                pred = predict_pure_3s_rk(k, s)
                if pred is not None:
                    self.assertEqual(actual_rk, pred, f"Mismatch for k={k}, s={s}")
                else:
                    # Boundary cancellation case: v2(s/2) + 3 == k => rk >= k + 1
                    self.assertGreaterEqual(actual_rk, k + 1, f"Boundary fail k={k}, s={s}")


class TestDoc04DecompositionAndPopcount(unittest.TestCase):
    """Verify Theorems 4.1 through 4.5."""

    def test_theorem_4_1_unshifted_collatz(self) -> None:
        for x in range(3, 2000, 2):
            cur = x
            for t in range(1, 9):
                cur, _ = collatz_odd_step(cur)
                u_t = unshifted_collatz(x, t)
                self.assertEqual(u_t >> v2(u_t), cur)

    def test_theorem_4_2_block_decomposition(self) -> None:
        for x in range(3, 500, 2):
            cur = x
            for t in range(1, 8):
                cur, _ = collatz_odd_step(cur)
                res = decompose_unshifted_collatz(x, t)
                self.assertEqual(res.trimmed_value, cur)

    def test_theorem_4_3_and_4_4_collision_timing(self) -> None:
        # Theorem 4.3: isolated repunit trailing-zero countdown
        for k in range(1, 25):
            x = (1 << k) - 1
            for s in range(k):
                u_s = unshifted_collatz(x, s)
                self.assertEqual(u_s, (3**s) * (1 << k) - (1 << s))
                self.assertEqual(v2(u_s), s)
            u_k = unshifted_collatz(x, k)
            self.assertEqual(u_k, (1 << k) * (3**k - 1))
            self.assertGreaterEqual(v2(u_k), k + 1)

        # Theorem 4.4: naive decomposition matches exact before first collision,
        # and gap-1 always collides at step rk.
        for x in range(5, 600, 2):
            decomp = decompose_blocks(x)
            if len(decomp.blocks) < 2:
                continue
            c_step = first_collision_step(x, max_steps=60)
            self.assertIsNotNone(c_step)
            assert c_step is not None
            # No collision before step rk
            self.assertGreaterEqual(c_step, decomp.rk)
            # Gap-1 collides at exactly step rk
            if decomp.gaps[0] == 1:
                self.assertEqual(c_step, decomp.rk)
            # For rk == 1, exact collision step is ceil((1 + g1) / 2)
            if decomp.rk == 1:
                expected_rk1_step = (1 + decomp.gaps[0] + 1) // 2
                self.assertEqual(c_step, expected_rk1_step)
            # Naive decomposition is exact for all steps <= c_step
            for t in range(0, min(c_step + 1, 10)):
                exact = decompose_unshifted_collatz(x, t).trimmed_value
                naive = naive_independent_decomposition(x, t)
                self.assertEqual(naive, exact)

    def test_theorem_4_5_exact_countdown_popcount(self) -> None:
        for k in range(1, 32):
            cur = (1 << k) - 1
            for s in range(k):
                self.assertEqual(popcount(cur), countdown_popcount_formula(k, s))
                if s >= 1:
                    # Verify carry-free disjointness of upper and lower parts
                    upper = (3**s - 1) << (k - s)
                    lower = (1 << (k - s)) - 1
                    self.assertEqual(upper & lower, 0)
                    self.assertEqual(upper + lower, cur)
                if s < k - 1:
                    cur, _ = collatz_odd_step(cur)


class TestDoc05BaseAgnosticWaveModel(unittest.TestCase):
    """Verify Theorems 5.1 through 5.4 and binomial carry resolution."""

    def test_binomial_carry_trace_equals_3_to_s(self) -> None:
        for s in range(0, 35):
            rows = binomial_carry_trace(s)
            reconstructed = sum(r["bit"] << r["power"] for r in rows)
            self.assertEqual(reconstructed, 3**s)

    def test_theorem_5_1_repunit_decay_and_initial_valuation(self) -> None:
        for k in range(1, 40):
            cur = (1 << k) - 1
            odd_cnt = even_cnt = 0
            target = 3**k - 1
            while cur != target:
                if cur % 2 == 1:
                    cur = 3 * cur + 1
                    odd_cnt += 1
                else:
                    cur //= 2
                    even_cnt += 1
                self.assertLessEqual(odd_cnt, k)
            self.assertEqual(odd_cnt, k)
            self.assertEqual(even_cnt, k)
            self.assertEqual(v2(target), initial_decay_valuation(k))

    def test_theorem_5_2_diophantine_step_encoding(self) -> None:
        for k in range(1, 45):
            sol = solve_repunit_diophantine(k)
            std_orbit = collatz_standard_orbit((1 << k) - 1)
            # Edge case k = 1: 2^1 - 1 = 1 starts at 1, while decay theorem walks 1->4->2->1 (3 steps).
            if k == 1:
                self.assertEqual(sol.total_standard_steps, 3)
                self.assertEqual(sol.total_odd_steps, 1)
                continue
            expected_total_steps = len(std_orbit) - 1
            expected_odd_steps = sum(1 for val in std_orbit[:-1] if val % 2 == 1)
            self.assertEqual(sol.total_standard_steps, expected_total_steps)
            self.assertEqual(sol.total_odd_steps, expected_odd_steps)

    def test_theorem_5_3_isolated_window_period_and_exact_mod8_density(self) -> None:
        # 1. Massive l = 100 verification (t = 2^98) with k = 130 >= l
        period_100 = isolated_window_period(100)
        self.assertEqual(period_100, 1 << 98)
        all_ones_100 = (1 << 100) - 1
        self.assertEqual(isolated_window_state(130, 100, period_100), all_ones_100)
        self.assertNotEqual(isolated_window_state(130, 100, period_100 - 1), all_ones_100)
        # Restriction failure when k < l (k = 13, l = 100)
        self.assertNotEqual(isolated_window_state(13, 100, period_100), all_ones_100)

        # 2. Exact period-averaged ones = (l + 2) / 2 for l = 3..10 (mod 8 invariant)
        for l in range(3, 11):
            p = isolated_window_period(l)
            avg_ones = sum(popcount(isolated_window_state(l + 5, l, t)) for t in range(p)) / p
            self.assertAlmostEqual(avg_ones, isolated_window_expected_ones(l), places=12)

    def test_theorem_5_4_carry_superposition_and_rk_wave(self) -> None:
        # Periodic carry geometric sum vs step-by-step simulation
        for k, p, period in [(6, 2, 3), (8, 0, 4), (5, 3, 2)]:
            state = (1 << k) - 1
            for t in range(1, 22):
                state = 3 * state
                if t % period == 0:
                    state += 1 << p
                self.assertEqual(state, periodic_carry_superposition(k, p, period, t))

        # Continuous rk carry wave annihilation matches trimmed Collatz countdown
        k = 25
        cur = (1 << k) - 1
        for s in range(0, k):
            self.assertEqual(cur, rk_countdown_wave_state(k, s))
            if s < k - 1:
                cur, _ = collatz_odd_step(cur)

        # Breach-window exact period average (solid k-s + (m-2)/2 for m >= 3)
        for m in range(3, 9):
            p = isolated_window_period(m)
            # Average popcount of (3^s - 1) mod 2^m over full period
            avg_upper = sum(popcount((pow(3, s, 1 << m) - 1) % (1 << m)) for s in range(p)) / p
            k_test, s_fixed = 10, 4
            l_test = (k_test - s_fixed) + m
            self.assertAlmostEqual(
                (k_test - s_fixed) + avg_upper,
                rk_breach_expected_ones(k_test, s_fixed, l_test),
                places=12,
            )


if __name__ == "__main__":
    unittest.main()
