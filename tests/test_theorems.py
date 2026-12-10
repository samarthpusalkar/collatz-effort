"""Comprehensive verification suite for every theorem in docs/01 through docs/30."""

from __future__ import annotations

import unittest

from collatz_research import (
    bad_parity_count,
    binomial_carry_trace,
    canonical_lattice_point,
    certified_pow_lower_trace,
    certified_pow_upper_trace,
    collatz_odd_orbit,
    collatz_odd_step,
    collatz_short_step,
    collatz_standard_orbit,
    collatz_standard_step,
    countdown_popcount_formula,
    decompose_blocks,
    decompose_unshifted_collatz,
    doeblin_contraction_mod3r,
    dual_residual_trace,
    evaluate_dual_lattice_cycle,
    expand_isolated_block,
    first_collision_step,
    height_exponent,
    initial_decay_valuation,
    is_repunit,
    isolated_window_expected_ones,
    isolated_window_period,
    isolated_window_state,
    lattice_collapse_value,
    lattice_coordinates,
    lattice_countdown_path,
    lattice_phase_mgf,
    lattice_phase_orbit,
    lattice_phase_stationary_mod3r,
    lattice_phase_step,
    lattice_step,
    lattice_value,
    max_primitive_fourier_coeff,
    mersenne_power_post_peak_collapse,
    naive_independent_decomposition,
    odd_matrix_coordinates,
    odd_matrix_value,
    parity_vector,
    periodic_carry_superposition,
    popcount,
    post_decay_mod_pow2,
    post_decay_odd,
    predict_carry_collisions,
    predict_first_order_carries,
    predict_pure_3s_rk,
    repunit_preimages,
    right_k,
    rk_breach_expected_ones,
    rk_countdown_wave_state,
    sign_and_constant_sensitivity_cycles,
    solve_repunit_diophantine,
    syracuse_stationary_mod3r,
    synthesize_3x,
    two_adic_post_decay_v2_sequence,
    two_adic_quarter_log3,
    unshifted_collatz,
    v2,
    v3,
    verify_affine_drift_contraction_and_peaks,
    verify_archimedean_slice_and_mod65536_sieve,
    verify_arbitrary_m_cycle_bounds,
    verify_constructive_closure_and_kraft_tree,
    verify_convergent_1cycle_certificate,
    verify_cross_field_bridges_and_2adic_isometry,
    verify_cycle_denominator_arithmetic,
    verify_divergent_complexity_and_cycle_moments,
    verify_double_step_clearance,
    verify_entropy_contraction_and_debruijn,
    verify_fast_growth_entropy_and_reverse_tree,
    verify_fast_growing_divergent_barriers,
    verify_global_bivariate_diophantine,
    verify_growth_complexity_and_mod12,
    verify_height_slice_and_uncertainty,
    verify_iet2_and_localized_christoffel,
    verify_iterated_double_step_world_record,
    verify_kernel_affine_sieve_and_mod1024_reduction,
    verify_m1_to_6_global_certificate,
    verify_matrix_modular_and_abc_barriers,
    verify_omega_and_deep_repunits,
    verify_peak_valley_rigidity_and_tail_sieve,
    verify_record_cycle_certificates,
    verify_sharp_entropy_multiplicity_and_reverse_tree,
    verify_sharp_korec_793_certificate,
    verify_stern_brocot_christoffel,
    verify_stern_brocot_renormalization,
    verify_survival_curve_and_borel_cantelli,
    verify_symbolic_complexity_and_delocalization,
    verify_world_record_m91_shells,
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


class TestDoc06LatticePhaseErgodicityAndTaoDuality(unittest.TestCase):
    """Verify Theorems 6.1 through 6.6."""

    def test_theorem_6_1_lattice_phase_and_23adic_conservation(self) -> None:
        for t in range(1, 5000, 2):
            st = lattice_phase_step(t)
            # Exact affine law: 2^(x+l) * P(t) = 3^x * t + (3^x - 2^x)
            self.assertEqual(
                (1 << (st.x + st.halvings)) * st.next_odd,
                (3**st.x) * t + ((3**st.x) - (1 << st.x)),
            )
            # Exact (2,3)-adic valuation conservation: v3(2^l * P(t) + 1) = v2(t + 1) + v3(t + 1)
            self.assertEqual(v3((1 << st.halvings) * st.next_odd + 1), v2(t + 1) + v3(t + 1))
            # Always coprime to 3
            self.assertNotEqual(st.next_odd % 3, 0)
            # Matches executing x + l shortened Collatz steps
            cur = t
            for _ in range(st.x + st.halvings):
                cur = collatz_short_step(cur)
            self.assertEqual(cur, st.next_odd)

    def test_theorem_6_2_parity_vector_bijection(self) -> None:
        for n_bits in range(1, 11):
            seen = {parity_vector(x, n_bits) for x in range(1 << n_bits)}
            self.assertEqual(len(seen), 1 << n_bits)

    def test_theorems_6_3_to_6_5_terras_korec_and_mgf(self) -> None:
        # MGF boundary identities M(0) = M(1) = 1, M(1/2) < 7/8
        self.assertAlmostEqual(lattice_phase_mgf(0.0), 1.0, places=12)
        self.assertAlmostEqual(lattice_phase_mgf(1.0), 1.0, places=12)
        self.assertLess(lattice_phase_mgf(0.5), 7.0 / 8.0)

        # Pure-integer Terras Markov bounds
        for n_bits in range(1, 28):
            bad = bad_parity_count(n_bits, n_bits)
            self.assertLessEqual(bad * bad * (128**n_bits), (121**n_bits) * ((1 << n_bits) ** 2))
            self.assertLessEqual(bad * bad * (1800**n_bits), (1681**n_bits) * ((1 << n_bits) ** 2))

        # Pure-integer Korec 7/8 and 5/6 bounds
        for m in range(1, 5):
            bad_78 = bad_parity_count(8 * m, 7 * m)
            self.assertLessEqual(
                (bad_78**3) * ((2**31 * 9**24) ** m),
                ((22**24) ** m) * ((1 << (8 * m)) ** 3),
            )
            bad_56 = bad_parity_count(6 * m, 5 * m)
            self.assertLessEqual(
                (bad_56**7) * ((2**47 * 35**42) ** m),
                ((76**42) ** m) * ((1 << (6 * m)) ** 7),
            )

    def test_theorem_6_6_exact_rational_tao_half_shift_duality(self) -> None:
        for r in (1, 2, 3):
            mod = 3**r
            pi_syr = syracuse_stationary_mod3r(r)
            pi_lat = lattice_phase_stationary_mod3r(r)
            self.assertEqual(sum(pi_syr.values()), 1)
            self.assertEqual(sum(pi_lat.values()), 1)
            # EXACT rational identity pi_LatP(a) == pi_Syr(2a mod 3^r)!
            for a in pi_lat:
                self.assertEqual(pi_lat[a], pi_syr[(2 * a) % mod])
            # Identical primitive 3-adic Fourier decay norms!
            self.assertAlmostEqual(
                max_primitive_fourier_coeff(pi_lat, r),
                max_primitive_fourier_coeff(pi_syr, r),
                places=12,
            )


class TestDoc07DualLatticeCyclesAndSteiner(unittest.TestCase):
    """Verify Theorems 7.1 through 7.5."""

    def test_theorem_7_1_dual_lattice_m_cycle_symmetry(self) -> None:
        # Trivial positive 1-cycle: t0 = 1 (y0 + 1 = +1)
        s1 = evaluate_dual_lattice_cycle([(1, 1)])
        self.assertTrue(s1.is_integer_cycle)
        self.assertEqual(s1.t0, 1)
        self.assertEqual(s1.y0_plus_1, 1)

        # Negative 1-cycle: t0 = -5 (y0 + 1 = -1)
        s_neg1 = evaluate_dual_lattice_cycle([(2, 1)])
        self.assertTrue(s_neg1.is_integer_cycle)
        self.assertEqual(s_neg1.t0, -5)
        self.assertEqual(s_neg1.y0_plus_1, -1)

        # Negative 2-cycle: t0 = -17 (y0 + 1 = -1)
        s_neg2 = evaluate_dual_lattice_cycle([(4, 1), (3, 3)])
        self.assertTrue(s_neg2.is_integer_cycle)
        self.assertEqual(s_neg2.t0, -17)
        self.assertEqual(s_neg2.y0_plus_1, -1)

    def test_theorem_7_2_repunit_cycle_exclusions_and_lock(self) -> None:
        for k in range(2, 60):
            rep = (1 << k) - 1
            st1 = lattice_phase_step(rep)
            self.assertNotEqual(st1.next_odd, rep)
            st2 = lattice_phase_step(st1.next_odd)
            self.assertNotEqual(st2.next_odd, rep)
            if k >= 3 and k % 2 == 1:
                self.assertEqual(st1.halvings, 1)
                self.assertEqual(st1.next_odd, (3**k - 1) // 2)
                self.assertEqual(right_k(st1.next_odd), 1)
                self.assertEqual(st2.halvings, v2(k + 1))

    def test_theorems_7_3_and_7_4_convergent_1cycle_certificate(self) -> None:
        cert = verify_convergent_1cycle_certificate()
        self.assertEqual(cert["determinant"], 1)
        self.assertTrue(cert["upper_convergent_ok"])
        self.assertTrue(cert["lower_convergent_ok"])
        self.assertTrue(cert["bernoulli_k30_ok"])
        self.assertTrue(cert["small_2_to_29_ok"])
        self.assertEqual(cert["all_1cycles_excluded_up_to"], 15600)


class TestDoc08TwoAdicStabilizationAndBarriers(unittest.TestCase):
    """Verify Theorems 8.1 through 8.3."""

    def test_theorem_8_1_quadratic_recurrence_and_2adic_stabilization(self) -> None:
        for u in (1, 3, 5, 7):
            lim = two_adic_quarter_log3(48, u=u)
            for a in range(1, 7):
                xa = post_decay_odd(a, u)
                xa1 = post_decay_odd(a + 1, u)
                # Exact quadratic recurrence X_{a+1} = X_a + 2^(a+1) * X_a^2
                self.assertEqual(xa1, xa + (1 << (a + 1)) * xa * xa)
                # Exact mod-4 theorem
                self.assertEqual(xa % 4, u % 4)
                # Exact 2-adic Cauchy match to (u/4)*log_2(3) mod 2^(a+1)
                self.assertEqual(xa % (1 << (a + 1)), lim % (1 << (a + 1)))
        # Mersenne-power Mod-16 lock for a >= 3
        for a in range(3, 8):
            xa = post_decay_odd(a, 1)
            self.assertEqual(xa % 16, 13)
            self.assertEqual(right_k(xa), 1)
            self.assertEqual(v2(3 * xa + 1), 3)
        # Universal 2-adic v2 prefix matches actual post-decay orbit of 2^(2^a) - 1
        univ = two_adic_post_decay_v2_sequence(u=1, precision_bits=64)
        self.assertEqual(univ[:6], [3, 1, 1, 4, 1, 1])

    def test_theorem_8_2_omega_3s_lower_bounds(self) -> None:
        for s in range(1, 200):
            w = popcount(3**s)
            self.assertGreaterEqual(w, 2)
            if s >= 3:
                self.assertGreaterEqual(w, 3)
            if s >= 3 and s % 2 == 1:
                self.assertGreaterEqual(w, 4)

    def test_theorem_8_3_dual_3delta_minus_1_recurrence(self) -> None:
        # Verify exact dual 3*Delta - 1 recurrence on integer-scaled residuals
        trace = dual_residual_trace(x=27, p=100, q=1, steps=20)
        for idx in range(len(trace) - 1):
            n, cur, res, delta = trace[idx]
            _, _, res_next, delta_next = trace[idx + 1]
            if cur % 2 == 0:
                self.assertEqual(res_next, res)
                self.assertEqual(delta_next, delta / 2)
            else:
                self.assertEqual(res_next, 3 * res - (1 << n))
                self.assertEqual(delta_next, (3 * delta - 1) / 2)


class TestDoc09HigherMCycles(unittest.TestCase):
    """Verify Theorems 9.1 through 9.4 (Universal m-cycle heights & global m <= 6 exclusions)."""

    def test_theorem_9_1_universal_m_cycle_height_on_chains(self) -> None:
        # Test exact height inequality 2^(p^(m-1)*K) <= (t0 + 1)^D_m on real lattice phase chains
        for start in (27, 31, 71, 255, 703):
            orbit = lattice_phase_orbit(start)
            for m in range(1, min(6, len(orbit) + 1)):
                K = sum(st.x for st in orbit[:m])
                # Simple (1, 2): 2^K <= (t0 + 1)^(2^m - 1)
                self.assertLessEqual(1 << K, (start + 1) ** ((1 << m) - 1))
                # Sharp (41, 65): 2^(41^(m-1)*K) <= (t0 + 1)^D_m(41, 65)
                num, den = height_exponent(m, 41, 65)
                self.assertLessEqual(num * K, den * ((start + 1).bit_length()))
                if m <= 3:
                    self.assertLessEqual(1 << (num * K), (start + 1) ** den)

    def test_theorems_9_3_and_9_4_global_m1_to_6_certificate(self) -> None:
        cert = verify_m1_to_6_global_certificate()
        self.assertEqual(cert["max_stopping_time_2_to_6000"], 81)
        self.assertTrue(cert["zone0_K_1_to_340_ok"])
        self.assertTrue(cert["zone1_p7_q7_ok"])
        self.assertTrue(cert["zone2_p9_q9_ok"])
        self.assertTrue(cert["zone3_p13_q13_ok"])
        self.assertTrue(cert["lmn_crossover_m6_ok"])
        self.assertEqual(cert["unconditional_K_excluded_up_to"], 301738)
        self.assertEqual(cert["global_m_excluded"], (1, 2, 3, 4, 5, 6))


class TestDoc10ThreeAdicSpectralGap(unittest.TestCase):
    """Verify Theorems 10.1 through 10.3 (3-adic regeneration, Doeblin gap, LTE, Eisenstein)."""

    def test_theorem_10_1_deterministic_3adic_regeneration_and_memory_erasure(self) -> None:
        for r in range(1, 6):
            mod = 3**r
            seen_by_l: dict[int, int] = {}
            for q in range(1, 200, 2):
                t = (1 << r) * q - 1  # rk(t) == r
                st = lattice_phase_step(t)
                self.assertEqual(((1 << st.halvings) * st.next_odd + 1) % mod, 0)
                if st.halvings in seen_by_l:
                    self.assertEqual(st.next_odd % mod, seen_by_l[st.halvings])
                else:
                    seen_by_l[st.halvings] = st.next_odd % mod

    def test_theorem_10_2_doeblin_minorization_and_spectral_gap(self) -> None:
        for r in (1, 2, 3):
            info = doeblin_contraction_mod3r(r)
            self.assertTrue(info["doeblin_minorization_holds"])
            self.assertTrue(info["tv_bound_holds"])
            if r == 1:
                self.assertEqual(info["exact_dobrushin_coeff"], 0)

    def test_theorem_10_3_lte_and_eisenstein_3fiber_contraction(self) -> None:
        for r in range(1, 7):
            mod = 3**r
            half = 3 ** (r - 1)
            self.assertEqual((pow(2, half, mod) + 1) % mod, 0)
            self.assertNotEqual((pow(2, half, mod * 3) + 1) % (mod * 3), 0)
            self.assertEqual((pow(2, 2 * half, mod) - 1) % mod, 0)
            self.assertNotEqual((pow(2, 2 * half, mod * 3) - 1) % (mod * 3), 0)
        for X in range(2, 50):
            a, b = X * X - 1, X - 1
            norm = a * a - a * b + b * b
            self.assertEqual(norm, (X - 1) ** 2 * (X * X + X + 1))
            self.assertLess(norm, (X * X + X + 1) ** 2)


class TestDoc11ShadowDualityAndRepunitDescent(unittest.TestCase):
    """Verify Theorems 11.1 through 11.3 (Shadow phase duality, >63% density, repunit collapse)."""

    def test_theorem_11_1_shadow_upward_collapse_and_phase_law(self) -> None:
        # Trace a dominated rational p/q = 1000/1 along n = 27's first phase (k=2, l=1)
        trace = dual_residual_trace(x=27, p=1000, q=1, steps=5)
        res0 = trace[0][2]
        res2 = trace[2][2]
        res3 = trace[3][2]
        # Exact upward shadow collapse: res_{0+2} - 2^2 = 3^2 * (res_0 - 2^0)
        self.assertEqual(res2 - (1 << 2), (3**2) * (res0 - 1))
        # Exact shadow phase law across (k=2, l=1): res_{3} = 3^2*(res_0 - 1) + 2^2
        self.assertEqual(res3, (3**2) * (res0 - 1) + (1 << 2))

    def test_theorem_11_2_trajectory_growth_bound_and_63_percent_cert(self) -> None:
        self.assertLess(3001**63, (1 << 100) * (1000**63))
        # Check multiplicative growth bound on non-decreasing segments
        x = 27
        cur = x
        k_cnt = 0
        floor_val = x
        for n in range(1, 50):
            if cur & 1:
                k_cnt += 1
            cur = collatz_short_step(cur)
            if cur < floor_val:
                break
            self.assertLessEqual(
                (1 << n) * (floor_val**k_cnt) * cur,
                ((3 * floor_val + 1) ** k_cnt) * x,
            )

    def test_theorem_11_3_universal_mersenne_power_post_peak_collapse(self) -> None:
        expected = [(3, 1), (9, 4), (21, 9), (63, 29)]
        for n_steps, exp_odd in expected:
            info = mersenne_power_post_peak_collapse(n_steps, u=1)
            self.assertEqual(info["odd_steps"], exp_odd)
        # Verify exact match with actual post_decay_odd for a = 8, 9 (N = 9)
        x0_9 = post_decay_mod_pow2(9, 8, u=1)
        for a in (8, 9):
            xa = post_decay_odd(a, 1)
            self.assertEqual(xa % (1 << 9), x0_9)
            self.assertEqual(parity_vector(xa, 9), parity_vector(x0_9, 9))
            cur = xa
            for _ in range(9):
                cur = collatz_short_step(cur)
            self.assertLess((1 << 9) * cur, (3**4) * xa + (3**4) * (1 << 9))


class TestDoc12ArbitraryCyclesAndEquivalences(unittest.TestCase):
    """Verify Theorems 12.1 through 12.3 (Arbitrary-m bounds & sign/constant sensitivity)."""

    def test_theorem_12_1_arbitrary_m_cycle_length_bounds(self) -> None:
        b = verify_arbitrary_m_cycle_bounds()
        self.assertTrue(b["unconditional_ok"])
        self.assertEqual(b["unconditional_min_K"], 94)
        self.assertEqual(b["unconditional_min_S"], 149)
        self.assertTrue(b["barina_floor_ok"])
        self.assertEqual(b["barina_min_K"], 301739)
        self.assertEqual(b["barina_min_S"], 478245)

    def test_theorem_12_2_sign_and_constant_sensitivity(self) -> None:
        sens = sign_and_constant_sensitivity_cycles()
        self.assertEqual([len(c) for c in sens["3n-1"]], [1, 3, 11])
        self.assertEqual([len(c) for c in sens["3n+5"]], [3, 2, 5, 5])


class TestDoc13CertifiedExpAndRecordCycles(unittest.TestCase):
    """Verify Theorems 13.1 through 13.3 (192-bit traces, Hercher 186B record, global m<=77/82)."""

    def test_theorem_13_1_certified_pow_traces(self) -> None:
        for base, exp in [(3, 53), (3, 190537), (3, 6586818670), (100000, 6309)]:
            tr_u, m_u, e_u = certified_pow_upper_trace(base, exp, 192)
            tr_l, m_l, e_l = certified_pow_lower_trace(base, exp, 192)
            self.assertEqual(len(tr_u), exp.bit_length())
            self.assertEqual(len(tr_l), exp.bit_length())
            # Lower bound <= upper bound
            self.assertLessEqual(m_l << e_l, m_u << e_u)

    def test_theorems_13_2_and_13_3_hercher_and_global_m77_m82(self) -> None:
        cert = verify_record_cycle_certificates()
        self.assertTrue(cert["hercher_2023_ok"])
        self.assertEqual(cert["hercher_min_K"], 72057431991)
        self.assertEqual(cert["hercher_min_S"], 114208327604)
        self.assertEqual(cert["hercher_min_standard_steps"], 186265759595)
        self.assertTrue(cert["barina68_m1_to_77_ok"])
        self.assertEqual(cert["barina68_max_m_excluded"], 77)
        self.assertTrue(cert["barina71_m1_to_82_ok"])
        self.assertEqual(cert["barina71_max_m_excluded"], 82)


class TestDoc14SharpKorecAndTaoCascade(unittest.TestCase):
    """Verify Theorems 14.1 through 14.3 (Korec 0.793, 3-fiber vanishing, sub-poly cascade)."""

    def test_theorems_14_1_and_14_3_korec_793_and_milestones(self) -> None:
        cert = verify_sharp_korec_793_certificate()
        self.assertTrue(cert["weight_cert_ok"])
        self.assertTrue(cert["decay_cert_ok"])
        self.assertTrue(cert["subpoly_milestones_ok"])
        self.assertLess(cert["gap_to_log4_3"], 0.0006)

    def test_theorem_14_2_eisenstein_3fiber_vanishing(self) -> None:
        # Exact 1 + omega^x + omega^(2x) = 0 in Z[omega] for every unit x coprime to 3
        def omega_pow(k: int) -> tuple[int, int]:
            r = k % 3
            return (1, 0) if r == 0 else ((0, 1) if r == 1 else (-1, -1))

        for x in range(1, 50):
            if x % 3 != 0:
                a0, b0 = omega_pow(0)
                a1, b1 = omega_pow(x)
                a2, b2 = omega_pow(2 * x)
                self.assertEqual((a0 + a1 + a2, b0 + b1 + b2), (0, 0))


class TestDoc15OmegaFourDivergentAndDeepRepunits(unittest.TestCase):
    """Verify Theorems 15.1 through 15.3 (omega(3^s)>=4, >63.09% density, N=255 repunits)."""

    def test_theorems_15_1_to_15_3_omega_density_and_deep_repunits(self) -> None:
        info = verify_omega_and_deep_repunits()
        self.assertTrue(info["omega_ge4_for_s_ge5_ok"])
        self.assertEqual(info["omega_le3_classification_0_to_500"], [0, 1, 2, 4])
        self.assertTrue(info["density_6309_floor_100k_ok"])
        # Verify exact odd-step counts matching Lean 4 kernel certificates
        expected = [
            (1, 127, 66),
            (1, 255, 135),
            (3, 63, 20),
            (3, 127, 47),
            (3, 255, 109),
            (5, 255, 121),
        ]
        for row, (exp_u, exp_n, exp_k) in zip(info["deep_repunit_collapses"], expected):
            self.assertEqual((row["u"], row["n_steps"], row["odd_steps"]), (exp_u, exp_n, exp_k))
        # Spot-check u=3, N=255 gives > 5.7e24x collapse!
        self.assertGreater(info["deep_repunit_collapses"][4]["collapse_factor"], 5.7e24)


class TestDoc16CycleArithmeticAndDivisibility(unittest.TestCase):
    """Verify Theorems 16.1 through 16.3 (Gersonides twin, Mod-24 lock, 21.69B-digit denom)."""

    def test_theorems_16_1_to_16_3_denom_arithmetic(self) -> None:
        info = verify_cycle_denominator_arithmetic()
        self.assertTrue(info["gersonides_twin_ok"])
        self.assertTrue(info["mod24_lock_ok"])
        self.assertEqual(info["allowed_mod24_residues"], [5, 7, 13, 23])
        self.assertGreater(info["barina_denom_min_decimal_digits"], 21_690_000_000)


class TestDoc17SternBrocotChristoffel(unittest.TestCase):
    """Verify Theorems 17.1 through 17.3 (Stern-Brocot SL_2(Z), Christoffel coprimality & extremality)."""

    def test_theorems_17_1_to_17_3_christoffel_and_extremality(self) -> None:
        info = verify_stern_brocot_christoffel(max_s=12)
        self.assertTrue(info["sb_determinant_23_smooth_ok"])
        self.assertTrue(info["universal_christoffel_coprime_ok"])
        self.assertTrue(info["christoffel_doubling_ok"])
        self.assertTrue(info["halbeisen_hungerbuhler_extremality_ok"])
        self.assertGreaterEqual(info["sb_pairs_checked"], 63)


class TestDoc18SternBrocotRenormalization(unittest.TestCase):
    """Verify Theorems 18.1 through 18.3 (Stern-Brocot 2-block & r-block exclusions up to r<=4000)."""

    def test_theorems_18_1_to_18_3_renormalization(self) -> None:
        info = verify_stern_brocot_renormalization()
        self.assertTrue(info["two_block_identity_ok"])
        self.assertTrue(info["all_renormalized_exclusions_ok"])
        self.assertEqual(info["max_r_excluded_overall"], 4000)
        r_bounds = [row["max_r_excluded"] for row in info["instantiations"]]
        self.assertEqual(r_bounds, [187, 170, 990, 4000])


class TestDoc19WorldRecordM91AndArcPartitions(unittest.TestCase):
    """Verify Theorems 19.1 through 19.3 (m<=88 at 2^68, world-record m<=91 at 2^71, m=92 ceiling)."""

    def test_theorems_19_1_to_19_3_world_record_m91(self) -> None:
        info = verify_world_record_m91_shells()
        self.assertTrue(info["unimodular_dets_ok"])
        self.assertTrue(info["barina68_m1_to_88_ok"])
        self.assertEqual(info["barina68_max_m_excluded"], 88)
        self.assertTrue(info["barina71_m1_to_91_ok"])
        self.assertEqual(info["barina71_max_m_excluded"], 91)
        self.assertTrue(info["m92_polytope_ceiling_witness_ok"])
        self.assertEqual(info["m92_witness_K"], 205632218873398596256)


class TestDoc20MatrixModularAndABCBarriers(unittest.TestCase):
    """Verify Theorems 20.1 through 20.3 (Cycle matrix balance, SNF cokernel, mod-5/7, ABC barrier)."""

    def test_theorems_20_1_to_20_3_matrix_modular_abc(self) -> None:
        info = verify_matrix_modular_and_abc_barriers()
        self.assertTrue(info["matrix_balance_ok"])
        self.assertTrue(info["cyclic_cokernel_snf_ok"])
        self.assertTrue(info["mod5_phase_sum_law_ok"])
        self.assertTrue(info["mod7_phase_sum_law_ok"])
        self.assertTrue(info["abc_squarefree_non_obstruction_ok"])


class TestDoc21IteratedDoubleStepWorldRecord(unittest.TestCase):
    """Verify Theorems 21.1 through 21.3 (Iterated Double-Step Tower, m<=90 at 2^68, NEW world record m<=93 at 2^71, m<=96 shells)."""

    def test_theorems_21_1_to_21_3_iterated_double_step_world_record(self) -> None:
        info = verify_iterated_double_step_world_record(verify_extended_levels=False)
        self.assertTrue(info["unimodular_dets_ok"])
        self.assertTrue(info["tower_transitions_ok"])
        c76 = info["clearance_B76_2pow68"]
        c118 = info["clearance_B118_2pow68"]
        self.assertTrue(c76["clearance_ok"])
        self.assertEqual(c76["total_3run_classes"], 2851)
        self.assertEqual(c76["failures"], 0)
        self.assertTrue(c118["clearance_ok"])
        self.assertEqual(c118["total_3run_classes"], 6904)
        self.assertEqual(c118["failures"], 0)
        self.assertTrue(info["barina68_m1_to_90_ok"])
        self.assertEqual(info["barina68_max_m_excluded"], 90)
        self.assertTrue(info["barina71_single_table_m1_to_92_ok"])
        self.assertTrue(info["barina71_world_record_m1_to_93_ok"])
        self.assertEqual(info["barina71_max_m_excluded_lean_kernel"], 93)
        self.assertTrue(info["barina71_5level_m1_to_96_shells_ok"])
        # Spot-check direct verify_double_step_clearance API at small bit-width too
        c20 = verify_double_step_clearance(20, target_exp=16)
        self.assertTrue(c20["clearance_ok"])
        self.assertEqual(c20["failures"], 0)


class TestDoc22IntervalExchangeAndLocalizedChristoffel(unittest.TestCase):
    """Verify Theorems 22.1 through 22.3 (2-IET Rigidity xMax>=2*tMin+3, Zero-Barina 1-Swap & 2B-Window Exclusions)."""

    def test_theorems_22_1_to_22_3_iet2_and_localized_christoffel(self) -> None:
        info = verify_iet2_and_localized_christoffel(max_k=20)
        self.assertTrue(info["rational_sharpness_ok"])
        self.assertTrue(info["sensitivity_contrast_ok"])
        self.assertTrue(info["iet2_christoffel_ok"])
        self.assertGreaterEqual(info["iet2_christoffel_checked"], 35)
        self.assertTrue(info["sb_det_ok"])
        self.assertEqual(info["sb_det_pairs_checked"], 127)
        self.assertTrue(info["one_swap_collapse_ok"])
        self.assertGreater(info["one_swaps_checked"], 500)
        self.assertTrue(info["window_collapse_ok"])
        self.assertGreater(info["window_samples_checked"], 100)
        self.assertTrue(info["convergent_dets_ok"])
        self.assertTrue(info["trace_checks_ok"])
        self.assertTrue(info["zero_barina_1swap_zones_ok"])
        self.assertTrue(info["parent_depth_barina68_ok"])
        self.assertEqual(info["parent_ku_floor"], 12776063961)
        self.assertEqual(info["parent_su_floor"], 20249582284)
        self.assertEqual(info["parent_kv_floor"], 6586818670)
        self.assertEqual(info["parent_sv_floor"], 10439860591)
        self.assertTrue(info["window_2billion_ok"])
        self.assertEqual(info["window_max_width"], 2_000_000_000)
        self.assertGreater(info["window_2b_margin_bits"], 2_400_000_000)


class TestDoc23SymbolicComplexityAndGlobalDelocalization(unittest.TestCase):
    """Verify Theorems 23.1 through 23.5 (Complexity <= 2.70L+200M, Macro W>(4/7)K, Global Hamming >300k, xMax>2*tMin+8M, Rotated SB Dets)."""

    def test_theorems_23_1_to_23_5_symbolic_complexity_and_delocalization(self) -> None:
        info = verify_symbolic_complexity_and_delocalization(max_k=24)
        self.assertTrue(info["collision_identity_ok"])
        self.assertGreaterEqual(info["collision_samples_checked"], 100)
        self.assertGreater(info["alpha_star"], 2.7095)
        self.assertTrue(info["cert_powers_ok"])
        self.assertTrue(info["poly_37_2m_ok"])
        self.assertEqual(info["e_lmn_b36"], 41_104)
        self.assertTrue(info["lin27_10_ok"])
        self.assertEqual(info["lin27_10_offset"], 200_000_000)
        self.assertTrue(info["periodic_3_8_ok"])
        self.assertTrue(info["macro_4_7_ok"])
        self.assertEqual(info["macro_window_floor"], 41_175_675_424)
        self.assertEqual(info["tmin_arc_max_b36"], 82_212)
        self.assertTrue(info["tmin_arc_ratio_ok"])
        self.assertTrue(info["hamming_300k_ok"])
        self.assertEqual(info["hamming_min_perturbations"], 300_000)
        self.assertGreater(info["hamming_b36_margin"], 400_000)
        self.assertTrue(info["dyn_range_8m_ok"])
        self.assertEqual(info["dyn_range_excess"], 8_000_000)
        self.assertGreater(info["dyn_range_b36_margin"], 20_000)
        self.assertTrue(info["sliver_predecessor_ok"])
        self.assertTrue(info["rotated_one_step_ok"])
        self.assertTrue(info["rotated_sb_det_u_ok"])
        self.assertTrue(info["rotated_sb_det_v_ok"])
        self.assertTrue(info["rotated_chr_coprime_ok"])
        self.assertGreaterEqual(info["rotated_sb_pairs_checked"], 150)
        self.assertGreaterEqual(info["rotated_sb_rotations_checked"], 2000)


class TestDoc24HeightSliceComplexityAndUncertainty(unittest.TestCase):
    """Verify Theorems 24.1 through 24.4 (Height-Slice Local Complexity, Multi-Valley, Uncertainty Principle, Syracuse Complexity)."""

    def test_theorems_24_1_to_24_4_height_slice_and_uncertainty(self) -> None:
        info = verify_height_slice_and_uncertainty()
        self.assertTrue(info["growth_decay_ok"])
        self.assertGreaterEqual(info["growth_decay_samples"], 150)
        self.assertTrue(info["cert_306_113_ok"])
        self.assertTrue(info["poly_2m_b37_ok"])
        self.assertTrue(info["sq_8e_b37_ok"])
        self.assertEqual(info["min_l_270_b36"], 14_016_464)
        self.assertEqual(info["min_l_200_b36"], 164_416)
        self.assertTrue(info["local_scale_270_ok"])
        self.assertTrue(info["local_scale_200_ok"])
        self.assertGreater(info["multi_valley_v2_slope"], 5.415)
        self.assertTrue(info["multi_valley_456_iet_ok"])
        self.assertGreater(info["iet4_osc_floor"], 38_069_400_000)
        self.assertGreater(info["iet100_osc_floor"], 1_153_500_000)
        self.assertEqual(info["quad_l_floor"], 337_947)
        self.assertGreater(info["quad_osc_floor"], 296_000)
        self.assertGreaterEqual(info["quad_digits_floor"], 101_732)
        self.assertTrue(info["uncertainty_ok"])
        self.assertGreater(info["syr_slope"], 2.704)
        self.assertEqual(info["min_r_syr_270_b36"], 16_442_000)
        self.assertTrue(info["syr_local_ok"])
        self.assertTrue(info["syr_macro_100m_ok"])


class TestDoc25GlobalBivariateDiophantineEquations(unittest.TestCase):
    """Verify Theorems 25.1 through 25.5 (Global Bivariate SB Determinants, (p,q)-Christoffel GCDs, Even Catalan-Pillai, (p,q)-adic W-Window & (p,q)-Affine Laws)."""

    def test_theorems_25_1_to_25_5_global_bivariate_diophantine(self) -> None:
        info = verify_global_bivariate_diophantine(max_depth=5)
        self.assertGreaterEqual(info["sb_pairs_checked"], 60)
        self.assertGreaterEqual(info["bivariate_rot_checks"], 2000)
        self.assertTrue(info["bivariate_det_ok"])
        self.assertTrue(info["bivariate_rot_det_ok"])
        self.assertGreaterEqual(info["pq_gcd_checks"], 1000)
        self.assertTrue(info["pq_gcd_divides_pm1_ok"])
        self.assertTrue(info["two_q_coprime_ok"])
        self.assertTrue(info["q_mod4_eq1_no_pos_sol_ok"])
        self.assertEqual(info["catalan_plus_solutions"], [(3, 1, 3)])
        self.assertEqual(info["catalan_minus_solutions"], [])
        self.assertTrue(info["catalan_even_ok"])
        self.assertGreaterEqual(info["window_checks"], 100)
        self.assertTrue(info["window_nonvanishing_ok"])
        self.assertGreaterEqual(info["pq_collision_checks"], 100)
        self.assertTrue(info["pq_collision_ok"])
        self.assertTrue(info["pq_growth_decay_ok"])
        self.assertGreater(info["critical_slopes"]["(2,3)"], 2.70)
        self.assertGreater(info["critical_slopes"]["(10,11)"], 25.0)


class TestDoc26DivergentComplexityAndCycleMoments(unittest.TestCase):
    """Verify Theorems 26.1 through 26.4 (Divergent-Orbit Complexity >=1.70*L, 2-Adic Return-Defect & Cycle Moments/Mass Concentration)."""

    def test_theorems_26_1_to_26_4_divergent_complexity_and_moments(self) -> None:
        info = verify_divergent_complexity_and_cycle_moments()
        self.assertTrue(info["cert_3_17_lt_2_27"])
        self.assertTrue(info["duality_ok"])
        self.assertGreater(info["div_slopes"]["(2,3)"], 1.709)
        self.assertGreater(info["div_slopes"]["(10,11)"], 24.15)
        self.assertGreaterEqual(info["aperiodic_checks"], 15)
        self.assertTrue(info["aperiodic_distinct_ok"])
        self.assertGreaterEqual(info["return_defect_checks"], 4000)
        self.assertTrue(info["return_defect_ok"])
        self.assertTrue(info["moment_hierarchy_ok"])
        self.assertTrue(info["two_tier_ok"])


class TestDoc27GrowthComplexityUncertaintyAndMod12Cycles(unittest.TestCase):
    """Verify Theorems 27.1 through 27.4 (Growth-Complexity Uncertainty, (p,q)-Adic Injectivity, Mod-12 Transitions & High-Altitude Compression)."""

    def test_theorems_27_1_to_27_4_growth_complexity_and_mod12(self) -> None:
        info = verify_growth_complexity_and_mod12()
        self.assertGreaterEqual(info["uncertainty_checks"], 5)
        self.assertTrue(info["uncertainty_ok"])
        self.assertGreaterEqual(info["pq_injective_checks"], 400)
        self.assertTrue(info["pq_injective_ok"])
        self.assertEqual(info["mod12_checks"], 1000)
        self.assertTrue(info["mod12_ok"])
        self.assertGreaterEqual(info["compression_checks"], 150)
        self.assertTrue(info["compression_ok"])


class TestDoc28FastGrowingDivergentOrbitBarriers(unittest.TestCase):
    """Verify Theorems 28.1 through 28.4 (Odd-Run Ceiling, Floor-Bounded Fast-Growth Density, 2-Adic Chernoff Extinction & <=1-Even-Step Exclusion)."""

    def test_theorems_28_1_to_28_4_fast_growing_divergent_barriers(self) -> None:
        info = verify_fast_growing_divergent_barriers()
        self.assertGreaterEqual(info["odd_run_checks"], 2000)
        self.assertTrue(info["odd_run_ok"])
        self.assertGreaterEqual(info["floor_mult_checks"], 1000)
        self.assertTrue(info["floor_mult_ok"])
        self.assertGreaterEqual(info["chernoff_checks"], 30)
        self.assertTrue(info["chernoff_ok"])
        self.assertTrue(info["cert_rho_4_5"])
        self.assertTrue(info["cert_rho_9_10"])
        self.assertTrue(info["two_even_window_ok"])


class TestDoc29EntropyContractionAndDeBruijnRigidity(unittest.TestCase):
    """Verify Theorems 29.1 through 29.4 (Entropy-Contraction Duality, De Bruijn Right-Special v2=L/3^K Rigidity & Sliding-Window Birkhoff Conservation)."""

    def test_theorems_29_1_to_29_4_entropy_contraction_and_debruijn(self) -> None:
        info = verify_entropy_contraction_and_debruijn()
        self.assertTrue(info["cert_301_10_ok"])
        self.assertTrue(info["entropy_duality_ok"])
        self.assertGreaterEqual(info["right_special_checks"], 250)
        self.assertTrue(info["right_special_ok"])
        self.assertGreaterEqual(info["birkhoff_checks"], 25)
        self.assertTrue(info["birkhoff_ok"])


class TestDoc30FastGrowthEntropyCeilingAndReverseTree(unittest.TestCase):
    """Verify Theorems 30.1 through 30.4 (Fast-Growth Entropy Ceilings, Telescoping Branching & Syracuse Reverse-Tree 4x+1 Coalescence)."""

    def test_theorems_30_1_to_30_4_fast_growth_entropy_and_reverse_tree(self) -> None:
        info = verify_fast_growth_entropy_and_reverse_tree()
        self.assertTrue(info["cert_gamma_3_10"])
        self.assertTrue(info["cert_gamma_9_20"])
        self.assertLess(info["entropy_cap_3_10"], 0.725)
        self.assertLess(info["entropy_cap_9_20"], 0.470)
        self.assertTrue(info["telescoping_ok"])
        self.assertGreaterEqual(info["reverse_tree_checks"], 100)
        self.assertTrue(info["reverse_tree_ok"])
        self.assertGreaterEqual(info["coalescence_checks"], 300)
        self.assertTrue(info["coalescence_ok"])


class TestDoc31SharpEntropyMultiplicityAndReverseTree(unittest.TestCase):
    """Verify Theorems 31.1 through 31.4 (Homogeneous Stirling-Chernoff Multiplicity, Sharp 0.9503 ln 2 Threshold & Complete Reverse-Tree Bijection)."""

    def test_theorems_31_1_to_31_4_sharp_entropy_and_reverse_tree(self) -> None:
        info = verify_sharp_entropy_multiplicity_and_reverse_tree()
        self.assertTrue(info["stirling_ok"])
        self.assertTrue(info["cert_3_41_lt_2_65"])
        self.assertTrue(info["cert_floor_2000"])
        self.assertTrue(info["cert_h2_sharp"])
        self.assertLess(info["sharp_entropy_threshold"], 0.9503)
        self.assertGreaterEqual(info["ray_checks"], 200)
        self.assertTrue(info["ray_geometry_ok"])
        self.assertGreaterEqual(info["bijection_checks"], 300)
        self.assertTrue(info["bijection_ok"])


class TestDoc32AffineDriftContractionAndPeaks(unittest.TestCase):
    """Verify Theorems 32.1 through 32.4 (Exact Affine Drift Envelope, Floor-Free 2-Adic Contraction Density, 3-Adic Ergodicity & Peak/Valley Mod-12 Laws)."""

    def test_theorems_32_1_to_32_4_affine_drift_and_peaks(self) -> None:
        info = verify_affine_drift_contraction_and_peaks()
        self.assertGreaterEqual(info["drift_checks"], 2000)
        self.assertTrue(info["drift_ok"])
        self.assertTrue(info["cyl_ok"])
        self.assertGreater(info["decay_rate"], 0.049)
        self.assertTrue(info["ergodic_ok"])
        self.assertGreaterEqual(info["peaks_checked"], 1000)
        self.assertGreaterEqual(info["valleys_checked"], 1000)
        self.assertTrue(info["peak_valley_ok"])


class TestDoc33PeakValleyRigidityAndTailSieve(unittest.TestCase):
    """Verify Theorems 33.1 through 33.4 (Peak-Valley Ascent Rigidity, Cycle Global-Extrema Conservation & Mod-32/Mod-96 Tail-Min Sieve)."""

    def test_theorems_33_1_to_33_4_peak_valley_and_sieve(self) -> None:
        info = verify_peak_valley_rigidity_and_tail_sieve()
        self.assertGreaterEqual(info["ascent_checks"], 100)
        self.assertTrue(info["ascent_ok"])
        self.assertGreaterEqual(info["cyclic_checks"], 2000)
        self.assertTrue(info["cyclic_pv_ok"])
        self.assertTrue(info["sieve_ok"])


class TestDoc34CrossFieldBridgesAnd2AdicIsometry(unittest.TestCase):
    """Verify Theorems 34.1 through 34.4 (Exact 2-Adic Isometry, Cyclic-Shift Prime Ideal, Refined Altitude Ceilings & Diophantine Squeeze)."""

    def test_theorems_34_1_to_34_4_cross_field_bridges(self) -> None:
        info = verify_cross_field_bridges_and_2adic_isometry()
        self.assertEqual(info["isometry_masks"], 256)
        self.assertTrue(info["isometry_ok"])
        self.assertTrue(info["cyclic_ideal_ok"])
        self.assertGreaterEqual(info["ceiling_checks"], 2000)
        self.assertTrue(info["ceiling_ok"])
        self.assertGreaterEqual(info["squeeze_checks"], 200)
        self.assertTrue(info["squeeze_ok"])


class TestDoc35ConstructiveClosureAndKraftTree(unittest.TestCase):
    """Verify Theorems 35.1 through 35.4 (Constructive ReachesOne Closure, Closed-Form Infinite Families, Mod-32 Reduction & Kraft Tree)."""

    def test_theorems_35_1_to_35_4_constructive_closure_and_kraft(self) -> None:
        info = verify_constructive_closure_and_kraft_tree()
        self.assertTrue(info["closed_form_ok"])
        self.assertEqual(info["stopped_classes_mod32"], 28)
        self.assertTrue(info["mod32_table_ok"])
        self.assertTrue(info["kraft_ok"])


class TestDoc36KernelAffineSieveAndMod1024(unittest.TestCase):
    """Verify Theorems 36.1 through 36.4 (Pure-Kernel Affine Stopping Sieve, Mod-1024 & Mod-3072 Sieves & Base 1..1023)."""

    def test_theorems_36_1_to_36_4_kernel_mod1024_sieve(self) -> None:
        info = verify_kernel_affine_sieve_and_mod1024_reduction()
        self.assertTrue(info["all_counts_ok"])
        self.assertTrue(info["base_1024_ok"])
        self.assertLessEqual(info["max_steps_1024"], 120)


class TestDoc37SurvivalCurveAndBorelCantelli(unittest.TestCase):
    """Verify Theorems 37.1 through 37.4 (Survival Curve Monotonicity, Exact S(1..10), Borel-Cantelli 9^-m & Measure-Zero Barrier)."""

    def test_theorems_37_1_to_37_4_survival_curve_and_borel_cantelli(self) -> None:
        info = verify_survival_curve_and_borel_cantelli()
        self.assertTrue(info["counts_ok"])
        self.assertTrue(info["monotone_ok"])
        self.assertEqual(info["plateaus_1_to_10"], [3, 6, 9])
        self.assertTrue(info["cert_9_13_lt_2_42"])
        self.assertTrue(info["geom_sum_ok"])


class TestDoc38ArchimedeanSliceAndMod65536(unittest.TestCase):
    """Verify Theorems 38.1 through 38.4 (Cylinder Propagation, Pruned Mod-65536 & Mod-196608 Sieves, Sharp Horizons D_*(10)=81 & D_*(16)=135)."""

    def test_theorems_38_1_to_38_4_archimedean_slice_and_mod65536(self) -> None:
        info = verify_archimedean_slice_and_mod65536_sieve()
        self.assertGreaterEqual(info["cylinder_checks"], 1000)
        self.assertTrue(info["cylinder_prop_ok"])
        self.assertTrue(info["pruned_equiv_ok"])
        self.assertTrue(info["counts_11_to_16_ok"])
        self.assertEqual(info["plateaus_1_to_16"], [3, 6, 9, 11, 14])
        self.assertEqual(info["surv_mod_65536"], 2114)
        self.assertGreater(info["elim_pct_65536"], 96.77)
        self.assertTrue(info["crt_dead_leaf_ok"])
        self.assertEqual(info["surv_mod_196608"], 4228)
        self.assertGreater(info["elim_pct_196608"], 97.84)
        self.assertEqual(info["horizon_B10"], 81)
        self.assertEqual(info["witness_B10"], 703)
        self.assertTrue(info["sharp_B10_ok"])
        self.assertEqual(info["horizon_B16"], 135)
        self.assertEqual(info["witness_B16"], 35655)
        self.assertTrue(info["sharp_B16_ok"])


if __name__ == "__main__":
    unittest.main()
