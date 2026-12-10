"""Reproducible computational studies for Monographs 06-22 (Phase Ergodicity, Tao Duality, Dual Cycles,
2-Adic Stabilization, Global m<=6/77/82/88/90/91/93/96 Cycles, Hercher 186B Record, Doeblin Gap,
Korec 0.793, omega(3^s)>=4, Ultra-Deep Repunits, Mod-24 Cycle Denominator Lock, Stern-Brocot
Christoffel & Renormalization up to r<=4000, World-Record m<=91 s-Arc Shells, Cycle Matrix /
Mod-5,7 / ABC Barriers, Iterated 2-Adic Double-Step Tower m<=93, and 2-IET Rigidity / Zero-Barina
1-Swap / 2-Billion-Step Localized Christoffel Exclusions).

Usage:
    PYTHONPATH=src python3 experiments/frontier_study.py [all|tao|mgf|cycles|stabilize|omega|m6|doeblin|repunit-drop|arbitrary|records|korec793|deep-repunits|denom|christoffel|renorm|m91|matrix-abc|m93|iet2]
"""

from __future__ import annotations

import argparse

from collatz_research import (
    bad_parity_count,
    doeblin_contraction_mod3r,
    evaluate_dual_lattice_cycle,
    height_exponent,
    lattice_phase_mgf,
    lattice_phase_stationary_mod3r,
    max_primitive_fourier_coeff,
    mersenne_power_post_peak_collapse,
    popcount,
    post_decay_odd,
    sign_and_constant_sensitivity_cycles,
    syracuse_stationary_mod3r,
    two_adic_post_decay_v2_sequence,
    two_adic_quarter_log3,
    v2,
    verify_affine_drift_contraction_and_peaks,
    verify_archimedean_slice_and_mod65536_sieve,
    verify_arbitrary_m_cycle_bounds,
    verify_constructive_closure_and_kraft_tree,
    verify_convergent_1cycle_certificate,
    verify_cross_field_bridges_and_2adic_isometry,
    verify_cycle_denominator_arithmetic,
    verify_divergent_complexity_and_cycle_moments,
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


def study_tao_duality() -> None:
    print("=" * 80)
    print("STUDY 1: Exact Rational 3-Adic Half-Shift Duality pi_LatP(a) == pi_Syr(2a) mod 3^r")
    print("=" * 80)
    print(f"{'r':>2}  {'3^r':>5}  {'units':>5}  {'exact_rational_match':>20}  {'|F_Syr|_max':>12}  {'|F_LatP|_max':>12}")
    print("-" * 80)
    for r in (1, 2, 3):
        mod = 3**r
        ps = syracuse_stationary_mod3r(r)
        pl = lattice_phase_stationary_mod3r(r)
        exact = all(pl[a] == ps[(2 * a) % mod] for a in pl)
        fs = max_primitive_fourier_coeff(ps, r)
        fl = max_primitive_fourier_coeff(pl, r)
        print(f"{r:2d}  {mod:5d}  {len(pl):5d}  {str(exact):>20s}  {fs:12.8f}  {fl:12.8f}")


def study_mgf_and_density() -> None:
    print("\n" + "=" * 80)
    print("STUDY 2: Lattice Phase MGF M(lambda) & Pure-Integer Terras/Korec Decay")
    print("=" * 80)
    for lam in (0.0, 0.25, 0.5, 0.75, 1.0):
        print(f"  lambda = {lam:4.2f} -> M(lambda) = {lattice_phase_mgf(lam):.8f}")
    print("\n  Exact bad parity fraction vs pure-Nat Markov upper bound (Terras: (121/128)^(N/2)):")
    for n_bits in (8, 16, 24, 32, 40):
        bad = bad_parity_count(n_bits, n_bits)
        actual = bad / (1 << n_bits)
        bound_7_4 = (121 / 128) ** (n_bits / 2)
        bound_26_15 = (1681 / 1800) ** (n_bits / 2)
        print(
            f"    N={n_bits:2d}: actual={actual:.6f}  <=  bound(26/15)={bound_26_15:.6f}"
            f"  <=  bound(7/4)={bound_7_4:.6f}"
        )


def study_dual_cycles() -> None:
    print("\n" + "=" * 80)
    print("STUDY 3: Dual Lattice m-Cycle Symmetry (Z+ vs Z-) & Steiner 1-Cycle Certificate")
    print("=" * 80)
    for label, phases in [
        ("Trivial Z+ 1-cycle (t0 = 1)", [(1, 1)]),
        ("Negative Z- 1-cycle (t0 = -5)", [(2, 1)]),
        ("Negative Z- 2-cycle (t0 = -17)", [(4, 1), (3, 3)]),
        ("Non-integer 2-cycle test", [(2, 2), (1, 1)]),
    ]:
        sol = evaluate_dual_lattice_cycle(phases)
        print(
            f"  {label:<34s}: K={sol.K}, L={sol.L}, denom={sol.denominator:5d}, "
            f"y0+1={str(sol.y0_plus_1):>8s}, t0={sol.t0}"
        )
    cert = verify_convergent_1cycle_certificate()
    print(f"\n  Convergent-Determinant Certificate: det={cert['determinant']}, "
          f"all 1-cycles excluded up to k = {cert['all_1cycles_excluded_up_to']}")


def study_2adic_stabilization() -> None:
    print("\n" + "=" * 80)
    print("STUDY 4: 2-Adic Quadratic Stabilization X_{a+1} = X_a + 2^(a+1) X_a^2 -> (u/4)*log_2(3)")
    print("=" * 80)
    for u in (1, 3, 5):
        lim = two_adic_quarter_log3(64, u=u)
        seq = two_adic_post_decay_v2_sequence(u=u, precision_bits=64)
        print(f"  u={u}: (u/4)*log_2(3) mod 16 = {lim % 16:2d} (mod 4 = {lim % 4}), "
              f"universal v2s = {seq[:14]}...")
    print("\n  Exact verification of X_{a+1} - X_a == 2^(a+1) * X_a^2 for u = 1:")
    for a in range(1, 7):
        xa = post_decay_odd(a, 1)
        xa1 = post_decay_odd(a + 1, 1)
        diff = xa1 - xa
        assert diff == (1 << (a + 1)) * xa * xa
        print(f"    a={a}: v2(X_{a+1} - X_{a}) = {v2(diff)} == a+1 = {a+1}, X_{a} mod 16 = {xa % 16:2d}")


def study_omega_lower_bounds() -> None:
    print("\n" + "=" * 80)
    print("STUDY 5: Elementary Lower Bounds on omega(3^s) (Theorem 8.2)")
    print("=" * 80)
    min_all_ge3 = min(popcount(3**s) for s in range(3, 500))
    min_odd_ge3 = min(popcount(3**s) for s in range(3, 500, 2))
    print(f"  Min omega(3^s) for 3 <= s < 500 (all) : {min_all_ge3} (proved >= 3 via Gersonides 1343)")
    print(f"  Min omega(3^s) for 3 <= s < 500 (odd) : {min_odd_ge3} (proved >= 4 via mod 8 + mod 3)")
    print(f"  Exact s <= 500 with omega(3^s) <= 5   : "
          f"{[(s, popcount(3**s)) for s in range(1, 501) if popcount(3**s) <= 5]}")


def study_m1_to_6_global() -> None:
    print("\n" + "=" * 80)
    print("STUDY 6: Universal m-Cycle Exponential Height & Global Exclusion for 1 <= m <= 6 (Doc 09)")
    print("=" * 80)
    for m in range(1, 7):
        num, den = height_exponent(m, 41, 65)
        print(f"  m={m}: sharp exponent 41^{m-1}/D_{m}(41,65) = {num/den:.8f}")
    cert = verify_m1_to_6_global_certificate()
    print(f"\n  Max stopping time (2..6000)         : {cert['max_stopping_time_2_to_6000']}")
    print(f"  Unconditional K excluded (m <= 6)   : up to K = {cert['unconditional_K_excluded_up_to']:,}")
    print(f"  Global m excluded (under LMN 1995)  : {cert['global_m_excluded']}")


def study_3adic_doeblin() -> None:
    print("\n" + "=" * 80)
    print("STUDY 7: 3-Adic Doeblin Spectral Gap & Eisenstein 3-Fiber Contraction (Doc 10)")
    print("=" * 80)
    print(f"{'r':>2}  {'3^r':>4}  {'eps_theory':>10}  {'eps_exact':>12}  {'dobrushin':>12}  {'eisenstein':>10}")
    print("-" * 80)
    for r in (1, 2, 3):
        info = doeblin_contraction_mod3r(r)
        print(
            f"{r:2d}  {info['modulus']:4d}  {str(info['theoretical_doeblin_eps']):>10s}  "
            f"{float(info['exact_doeblin_eps']):12.6f}  {float(info['exact_dobrushin_coeff']):12.6f}  "
            f"{info['eisenstein_fiber_factor']:10.6f}"
        )


def study_repunit_post_peak_collapse() -> None:
    print("\n" + "=" * 80)
    print("STUDY 8: Universal 2-Adic Post-Peak Collapse for Infinite Repunits 2^(2^a) - 1 (Doc 11)")
    print("=" * 80)
    for n_steps in (3, 9, 21, 63):
        info = mersenne_power_post_peak_collapse(n_steps, u=1)
        print(
            f"  N={n_steps:2d} (all a >= {info['valid_for_all_a_ge']:2d}): "
            f"oddSteps={info['odd_steps']:2d}, drop factor > {info['collapse_factor']:10,.1f}x"
        )


def study_arbitrary_m_and_sensitivity() -> None:
    print("\n" + "=" * 80)
    print("STUDY 9: Arbitrary-m Universal Cycle Bounds & Sign/Constant Sensitivity (Doc 12)")
    print("=" * 80)
    b = verify_arbitrary_m_cycle_bounds()
    print(f"  Unconditional arbitrary-m bound : K >= {b['unconditional_min_K']}, "
          f"S >= {b['unconditional_min_S']} ({b['unconditional_min_standard_steps']} std steps)")
    print(f"  Under Barina floor (t >= 2^68)  : K >= {b['barina_min_K']:,}, "
          f"S >= {b['barina_min_S']:,} ({b['barina_min_standard_steps']:,} std steps)")
    sens = sign_and_constant_sensitivity_cycles()
    for name, cycs in sens.items():
        print(f"  Positive cycles of {name:<4s}        : {cycs}")


def study_record_cycles() -> None:
    print("\n" + "=" * 80)
    print("STUDY 10: 192-Bit Certified Hercher 186.26B Record & Global m<=77 / m<=82 (Doc 13)")
    print("=" * 80)
    c = verify_record_cycle_certificates()
    print(f"  Hercher 2023 arbitrary-m (2^68) : K >= {c['hercher_min_K']:,}, S >= {c['hercher_min_S']:,} "
          f"({c['hercher_min_standard_steps']:,} std steps), ok={c['hercher_2023_ok']}")
    print(f"  Global m excluded (2^68 + LMN)  : 1 <= m <= {c['barina68_max_m_excluded']} (ok={c['barina68_m1_to_77_ok']})")
    print(f"  Global m excluded (2^71 + LMN)  : 1 <= m <= {c['barina71_max_m_excluded']} (ok={c['barina71_m1_to_82_ok']})")


def study_sharp_korec_793() -> None:
    print("\n" + "=" * 80)
    print("STUDY 11: Sharp Korec theta=793/1000=0.793 & Sub-Polynomial Cascade (Doc 14)")
    print("=" * 80)
    c = verify_sharp_korec_793_certificate()
    print(f"  Exponent theta                  : {c['theta']} = {c['theta_float']:.6f} "
          f"(gap to log_4 3: {c['gap_to_log4_3']:.6f})")
    print(f"  Certified weight & decay        : weight={c['weight_cert_ok']}, decay={c['decay_cert_ok']}")
    print(f"  Sub-polynomial milestones       : n^0.1 in {c['stages_for_n_0_1']}, "
          f"n^0.01 in {c['stages_for_n_0_01']}, n^0.001 in {c['stages_for_n_0_001']} stages")


def study_omega_and_deep_repunits() -> None:
    print("\n" + "=" * 80)
    print("STUDY 12: omega(3^s)>=4 (s>=5), >63.09% Floor & Ultra-Deep Repunits (Doc 15)")
    print("=" * 80)
    info = verify_omega_and_deep_repunits()
    print(f"  Exact omega(3^s)<=3 (0..500)    : {info['omega_le3_classification_0_to_500']}")
    print(f"  6309/10000 floor-100k cert      : {info['density_6309_floor_100k_ok']}")
    for r in info["deep_repunit_collapses"]:
        print(f"  u={r['u']}, N={r['n_steps']:3d} (all a>={r['valid_for_all_a_ge']:3d}): "
              f"K={r['odd_steps']:3d}, drop factor > {r['collapse_factor']:.3e}x")


def study_cycle_denom_arithmetic() -> None:
    print("\n" + "=" * 80)
    print("STUDY 13: Gersonides Twin, Mod-24 Lock & 21.69B-Digit Cycle Denom (Doc 16)")
    print("=" * 80)
    info = verify_cycle_denominator_arithmetic()
    print(f"  2^S = 3^K + 1 solutions         : {info['gersonides_twin_solutions']}")
    print(f"  Allowed (2^S - 3^K) mod 24      : {info['allowed_mod24_residues']}")
    print(f"  Min denom bits (2^68 + LMN)     : > {info['barina_denom_min_bits']:,} bits "
          f"(> {info['barina_denom_min_decimal_digits']:,} decimal digits)")


def study_stern_brocot_christoffel() -> None:
    print("\n" + "=" * 80)
    print("STUDY 14: Stern-Brocot Determinant, Christoffel Coprimality & Extremality (Doc 17)")
    print("=" * 80)
    info = verify_stern_brocot_christoffel()
    for k, v in info.items():
        print(f"  {k:<38s}: {v}")


def study_stern_brocot_renormalization() -> None:
    print("\n" + "=" * 80)
    print("STUDY 15: Stern-Brocot Renormalized 2-Block & r-Block Exclusions up to r<=4000 (Doc 18)")
    print("=" * 80)
    info = verify_stern_brocot_renormalization()
    print(f"  Exact 2-block cross-identities  : {info['two_block_identity_ok']}")
    for row in info["instantiations"]:
        print(
            f"  {row['pair']:<20s}  r<={row['max_r_excluded']:4d}  "
            f"Delta={row['delta']:>10,d}  margin={row['margin_ratio']:.3f}x  ok={row['ok']}"
        )


def study_world_record_m91() -> None:
    print("\n" + "=" * 80)
    print("STUDY 16: World-Record s-Arc Shells m<=88 (2^68), m<=91 (2^71) & m=92 Ceiling (Doc 19)")
    print("=" * 80)
    info = verify_world_record_m91_shells()
    print(f"  Barina 2021 (2^68) + LMN        : m <= {info['barina68_max_m_excluded']} (ok={info['barina68_m1_to_88_ok']})")
    print(f"  Barina 2025 (2^71) + LMN        : m <= {info['barina71_max_m_excluded']} WORLD RECORD MATCH (ok={info['barina71_m1_to_91_ok']})")
    print(f"  m=92 ceiling witness K=q43      : {info['m92_witness_K']:,} (needs > 2^{info['m92_witness_required_bits']})")


def study_matrix_modular_and_abc() -> None:
    print("\n" + "=" * 80)
    print("STUDY 17: Cycle Matrix M*x=1, SNF Cokernel, Mod-5/7 Laws & ABC Barrier (Doc 20)")
    print("=" * 80)
    info = verify_matrix_modular_and_abc_barriers()
    for k, v in info.items():
        print(f"  {k:<36s}: {v}")


def study_world_record_m93() -> None:
    print("\n" + "=" * 80)
    print("STUDY 18: Iterated 2-Adic Double-Step Tower & NEW WORLD RECORD m<=93 (Doc 21)")
    print("=" * 80)
    info = verify_iterated_double_step_world_record(verify_extended_levels=False)
    print(f"  Unimodular dets & tower links   : dets={info['unimodular_dets_ok']}, tower={info['tower_transitions_ok']}")
    print(f"  B=76  clearance vs 2^68         : {info['clearance_B76_2pow68']}")
    print(f"  B=118 clearance vs 2^68         : {info['clearance_B118_2pow68']}")
    print(f"  Barina 2021 (2^68) + LMN        : m <= {info['barina68_max_m_excluded']} (ok={info['barina68_m1_to_90_ok']})")
    print(f"  Barina 2025 (2^71) single-table : m <= 92 (ok={info['barina71_single_table_m1_to_92_ok']})")
    print(f"  Barina 2025 (2^71) 2-level Lean : m <= {info['barina71_max_m_excluded_lean_kernel']} NEW WORLD RECORD (ok={info['barina71_world_record_m1_to_93_ok']})")
    print(f"  5-level tower (B=184,289,455)   : m <= 96 shells ok={info['barina71_5level_m1_to_96_shells_ok']}")
    print(f"  Effective amplification rate    : sqrt(log_2 3) = {info['sqrt_log2_3_effective_rate']}")


def study_iet2_localized() -> None:
    print("\n" + "=" * 80)
    print("STUDY 19: 2-IET Rigidity, Zero-Barina 1-Swap & 2B-Window Christoffel Exclusions (Doc 22)")
    print("=" * 80)
    info = verify_iet2_and_localized_christoffel(max_k=24)
    print(f"  Rational 2-IET sharpness        : {info['rational_sharpness_ratio']} (ok={info['rational_sharpness_ok']})")
    print(f"  3n-1 (7/5) & 3n+5 (37/23) < 2   : {info['sensitivity_contrast_ok']}")
    print(f"  Christoffel 2-IET orbits (<2)   : {info['iet2_christoffel_checked']} checked (ok={info['iet2_christoffel_ok']})")
    print(f"  Stern-Brocot exact dets (d<=6)  : {info['sb_det_pairs_checked']} pairs (ok={info['sb_det_ok']})")
    print(f"  1-swap oddness & collapse       : {info['one_swaps_checked']} perturbations (ok={info['one_swap_collapse_ok']})")
    print(f"  W-window oddness & collapse     : {info['window_samples_checked']} windows (ok={info['window_collapse_ok']})")
    print(f"  Zero-Barina 1-swap 4-zone cert  : ok={info['zero_barina_1swap_zones_ok']}")
    print(
        f"  Barina 2^68 SB parent depth     : K_u>={info['parent_ku_floor']:,}, "
        f"K_v>={info['parent_kv_floor']:,}, min(S_u,S_v)>={info['parent_sv_floor']:,} "
        f"(ok={info['parent_depth_barina68_ok']})"
    )
    print(
        f"  2B-step localized exclusion     : W<={info['window_max_width']:,}, "
        f"margin={info['window_2b_margin_bits']:,} bits (ok={info['window_2billion_ok']})"
    )


def study_symbolic_delocalization() -> None:
    print("\n=== Study 20: Symbolic Complexity <=2.70L+200M, Macro W>(4/7)K, Global Hamming >300k, xMax>2*tMin+8M & Rotated SB (Doc 23) ===")
    info = verify_symbolic_complexity_and_delocalization(max_k=24)
    print(f"  Binary collision identity       : {info['collision_samples_checked']} samples (ok={info['collision_identity_ok']})")
    print(f"  Critical slope alpha*           : {info['alpha_star']} > 2.70 (lin27/10+200M ok={info['lin27_10_ok']})")
    print(f"  Periodic overlap >= (3/8)*S     : ok={info['periodic_3_8_ok']} (E_36={info['e_lmn_b36']:,})")
    print(
        f"  Macro Christoffel W>(4/7)*K     : floor>={info['macro_window_floor']:,} steps "
        f"(ok={info['macro_4_7_ok']}), tMin-arc<={info['tmin_arc_max_b36']:,} (ratio<1/40k ok={info['tmin_arc_ratio_ok']})"
    )
    print(
        f"  Global Hamming d > 300,000      : margin={info['hamming_b36_margin']:,} (ok={info['hamming_300k_ok']})"
    )
    print(
        f"  Dynamic range x_max>2*tMin+8M   : margin={info['dyn_range_b36_margin']:,}, "
        f"sliver pred ok={info['sliver_predecessor_ok']} (ok={info['dyn_range_8m_ok']})"
    )
    print(
        f"  Rotated SB dets (u, v) & copr.  : {info['rotated_sb_pairs_checked']} pairs, "
        f"{info['rotated_sb_rotations_checked']:,} rotations "
        f"(1-step={info['rotated_one_step_ok']}, u={info['rotated_sb_det_u_ok']}, "
        f"v={info['rotated_sb_det_v_ok']}, coprime={info['rotated_chr_coprime_ok']})"
    )


def study_height_slice_uncertainty() -> None:
    print("\n=== Study 21: Height-Slice Local Complexity, Multi-Valley, Uncertainty Principle & Syracuse Complexity (Doc 24) ===")
    info = verify_height_slice_and_uncertainty()
    print(f"  Exact growth/decay laws         : {info['growth_decay_samples']} samples (ok={info['growth_decay_ok']})")
    print(f"  Microscopic local scale 2.70*L  : L >= {info['min_l_270_b36']:,} (ok={info['local_scale_270_ok']})")
    print(f"  Microscopic local scale 2.00*L  : L >= {info['min_l_200_b36']:,} (ok={info['local_scale_200_ok']})")
    print(f"  Multi-valley V>=2 (4/5/6-IETs)  : slope > {info['multi_valley_v2_slope']} (ok={info['multi_valley_456_iet_ok']})")
    print(
        f"  Uncertainty (k-IET & L^2)       : 4-IET osc>{info['iet4_osc_floor']:,}, "
        f"100-IET osc>{info['iet100_osc_floor']:,}, L^2 osc>{info['quad_osc_floor']:,}, "
        f"M>{info['quad_digits_floor']:,} digits (ok={info['uncertainty_ok']})"
    )
    print(
        f"  Unbounded-alphabet Syracuse     : slope>{info['syr_slope']}, R>={info['min_r_syr_270_b36']:,} "
        f"(local={info['syr_local_ok']}, macro+100M={info['syr_macro_100m_ok']})"
    )


def study_global_bivariate_diophantine() -> None:
    print("\n=== Study 22: Global Bivariate & (p, q)-adic Diophantine Equations (Doc 25) ===")
    info = verify_global_bivariate_diophantine(max_depth=5)
    print(
        f"  Bivariate SB dets over Z^2      : {info['sb_pairs_checked']} pairs, "
        f"{info['bivariate_rot_checks']:,} rotated checks "
        f"(det={info['bivariate_det_ok']}, rot={info['bivariate_rot_det_ok']})"
    )
    print(
        f"  Universal (p, q)-Christoffel    : {info['pq_gcd_checks']:,} checks "
        f"(gcd|(p-1)={info['pq_gcd_divides_pm1_ok']}, (2,q) coprime={info['two_q_coprime_ok']}, "
        f"q=1 mod 4 no pos={info['q_mod4_eq1_no_pos_sol_ok']})"
    )
    print(
        f"  Even Catalan-Pillai 2^S+-1=q^2m : plus={info['catalan_plus_solutions']}, "
        f"minus={info['catalan_minus_solutions']} (ok={info['catalan_even_ok']})"
    )
    print(
        f"  Universal (p, q)-adic W-window  : {info['window_checks']} checks "
        f"(Omega != 0 mod p ok={info['window_nonvanishing_ok']})"
    )
    print(
        f"  Universal (p, q)-affine laws    : {info['pq_collision_checks']} checks "
        f"(collision={info['pq_collision_ok']}, growth/decay={info['pq_growth_decay_ok']})"
    )
    print(f"  Critical complexity alpha_*(p,q): {info['critical_slopes']}")


def study_divergent_complexity_and_moments() -> None:
    print("\n=== Study 23: Divergent-Orbit Symbolic Complexity, 2-Adic Return-Defect & Cycle Moments (Doc 26) ===")
    info = verify_divergent_complexity_and_cycle_moments()
    print(f"  Certificate 3^17 < 2^27 (1.70)  : {info['cert_3_17_lt_2_27']} (duality alpha_cyc-alpha_div=1 ok={info['duality_ok']})")
    print(f"  Divergent slopes alpha_div(p,q) : {info['div_slopes']}")
    print(f"  Aperiodic distinct factors (27) : {info['aperiodic_checks']} scales (ok={info['aperiodic_distinct_ok']})")
    print(f"  Exact 2-adic return-defect      : {info['return_defect_checks']:,} checks (ok={info['return_defect_ok']})")
    print(f"  Cycle moment hierarchy & 2-tier : moments={info['moment_hierarchy_ok']}, two-tier={info['two_tier_ok']}")


def study_growth_complexity_and_mod12() -> None:
    print("\n=== Study 24: Growth-Complexity Uncertainty, (p,q)-Adic Injectivity & Mod-12 Cycle Laws (Doc 27) ===")
    info = verify_growth_complexity_and_mod12()
    print(f"  Growth-Complexity Uncertainty   : {info['uncertainty_checks']} scales (ok={info['uncertainty_ok']})")
    print(f"  Universal (p,q)-adic injectivity: {info['pq_injective_checks']:,} inputs (ok={info['pq_injective_ok']})")
    print(f"  Mod-3/Mod-4/Mod-12 cycle laws   : {info['mod12_checks']:,} transitions (ok={info['mod12_ok']})")
    print(f"  High-altitude pair compression  : {info['compression_checks']} pairs (ok={info['compression_ok']})")


def study_fast_growing_divergent_barriers() -> None:
    print("\n=== Study 25: Unconditional Barriers Against Fast-Growing Divergent Orbits (Doc 28) ===")
    info = verify_fast_growing_divergent_barriers()
    print(f"  Odd-run ceiling 2^(r+t)<=3^t(x+1): {info['odd_run_checks']:,} checks (ok={info['odd_run_ok']})")
    print(f"  Floor-bounded fast-growth law   : {info['floor_mult_checks']:,} checks (ok={info['floor_mult_ok']})")
    print(
        f"  2-adic Chernoff extinction      : {info['chernoff_checks']} checks (ok={info['chernoff_ok']}), "
        f"rho=4/5 (<1/6)={info['cert_rho_4_5']}, rho=9/10 (<1/39)={info['cert_rho_9_10']}"
    )
    print(f"  >=2 even steps per window (28.4): {info['two_even_window_ok']}")


def study_entropy_contraction_and_debruijn() -> None:
    print("\n=== Study 26: Entropy-Contraction Duality & De Bruijn Right-Special Rigidity (Doc 29) ===")
    info = verify_entropy_contraction_and_debruijn()
    print(f"  Entropy-Contraction Duality     : cert_301_10={info['cert_301_10_ok']}, duality={info['entropy_duality_ok']}")
    print(f"  De Bruijn right-special v2=L/3^K: {info['right_special_checks']} pairs (ok={info['right_special_ok']})")
    print(f"  Sliding-window Birkhoff sum=L*K : {info['birkhoff_checks']} windows (ok={info['birkhoff_ok']})")


def study_fast_growth_entropy_and_reverse_tree() -> None:
    print("\n=== Study 27: Fast-Growth Entropy Ceiling & Syracuse Reverse-Tree Coalescence (Doc 30) ===")
    info = verify_fast_growth_entropy_and_reverse_tree()
    print(
        f"  Fast-growth entropy ceilings    : gamma=0.30 -> h<={info['entropy_cap_3_10']} ln2 ({info['cert_gamma_3_10']}), "
        f"gamma=0.45 -> h<={info['entropy_cap_9_20']} ln2 ({info['cert_gamma_9_20']})"
    )
    print(f"  Telescoping branching law       : ok={info['telescoping_ok']}")
    print(f"  Syracuse reverse-tree classes   : {info['reverse_tree_checks']} odd targets (ok={info['reverse_tree_ok']})")
    print(f"  Exact 4x+1 chain coalescence    : {info['coalescence_checks']} pairs (ok={info['coalescence_ok']})")


def study_sharp_entropy_multiplicity_and_reverse_tree() -> None:
    print("\n=== Study 28: Sharp H_2(log_3 2) Multiplicity & Complete Syracuse Reverse-Tree Geometry (Doc 31) ===")
    info = verify_sharp_entropy_multiplicity_and_reverse_tree()
    print(f"  Stirling-Chernoff multiplicity  : ok={info['stirling_ok']}")
    print(
        f"  Sharp (65,41) H_2 threshold     : 3^41<2^65={info['cert_3_41_lt_2_65']}, floor2000={info['cert_floor_2000']}, "
        f"803/845={info['sharp_entropy_threshold']:.6f} ln2 (H_2(log_3 2)={info['h2_log3_2']:.6f} ln2, cert={info['cert_h2_sharp']})"
    )
    print(f"  2-adic & mod-3 ray geometry     : {info['ray_checks']} steps (ok={info['ray_geometry_ok']})")
    print(f"  Complete preimage bijection     : {info['bijection_checks']} odd preimages (ok={info['bijection_ok']})")


def study_affine_drift_contraction_and_peaks() -> None:
    print("\n=== Study 29: Exact Affine Drift, Floor-Free 2-Adic Density & Peak/Valley Mod-12 Laws (Doc 32) ===")
    info = verify_affine_drift_contraction_and_peaks()
    print(f"  Exact affine drift envelope     : {info['drift_checks']} windows (ok={info['drift_ok']})")
    print(f"  Floor-free 2-adic contraction   : cyl_ok={info['cyl_ok']}, decay_rate=42/845={info['decay_rate']:.6f}")
    print(f"  3-adic full-cycle ergodicity    : ok={info['ergodic_ok']}")
    print(
        f"  Peak (=5) & Valley (7,11) mod12 : {info['peaks_checked']} peaks, {info['valleys_checked']} valleys "
        f"(ok={info['peak_valley_ok']})"
    )


def study_peak_valley_rigidity_and_tail_sieve() -> None:
    print("\n=== Study 30: Peak-Valley Ascent Rigidity, Cycle Extrema & Mod-32/Mod-96 Tail-Min Sieve (Doc 33) ===")
    info = verify_peak_valley_rigidity_and_tail_sieve()
    print(f"  Peak-valley ascent rigidity     : {info['ascent_checks']} chains (ok={info['ascent_ok']})")
    print(f"  Cyclic peak=valley conservation : {info['cyclic_checks']} binary words (ok={info['cyclic_pv_ok']})")
    print(f"  Mod-32 (4/32) & Mod-96 (8/96)   : surv32={info['surv32']}, surv96={info['surv96']} (ok={info['sieve_ok']})")


def study_cross_field_bridges_and_2adic_isometry() -> None:
    print("\n=== Study 31: 2-Adic Isometry, Cyclic-Shift Prime Ideal & Cross-Field Diophantine Bridges (Doc 34) ===")
    info = verify_cross_field_bridges_and_2adic_isometry()
    print(f"  Exact 2-adic isometry (L=8)     : {info['isometry_masks']} masks (ok={info['isometry_ok']})")
    print(f"  Cyclic-shift ideal obstruction  : ok={info['cyclic_ideal_ok']}")
    print(f"  Refined & (3/2)^K ceilings      : {info['ceiling_checks']} windows (ok={info['ceiling_ok']})")
    print(f"  Diophantine approximation sqz   : {info['squeeze_checks']} windows (ok={info['squeeze_ok']})")


def study_constructive_closure_and_kraft_tree() -> None:
    print("\n=== Study 32: Constructive ReachesOne Closure, Mod-32 Reduction & Kraft Stopping Tree (Doc 35) ===")
    info = verify_constructive_closure_and_kraft_tree()
    print(f"  Closed-form infinite families   : ok={info['closed_form_ok']}")
    print(f"  Mod-32 5-step table (87.5%)     : {info['stopped_classes_mod32']}/32 classes (ok={info['mod32_table_ok']})")
    print(f"  Constructive Kraft partition    : ok={info['kraft_ok']}")


def study_kernel_affine_sieve_and_mod1024() -> None:
    print("\n=== Study 33: Pure-Kernel Mod-1024 (93.75%) & Mod-3072 (95.83%) Constructive Sieves (Doc 36) ===")
    info = verify_kernel_affine_sieve_and_mod1024_reduction()
    print(f"  Mod-256 constructive sieve      : {info['drops_256']}/256 drop ({info['surv_256']} survivors, 92.58%)")
    print(f"  Mod-1024 constructive sieve     : {info['drops_1024']}/1024 drop ({info['surv_1024']} survivors, 93.75%)")
    print(f"  Mod-768 & Mod-3072 dead-leaf    : {info['surv_768']}/768 (4.95%), {info['surv_3072']}/3072 (4.17%)")
    print(f"  Base 1 <= x < 1024 reaches 1    : ok={info['base_1024_ok']} (max {info['max_steps_1024']} steps)")


def study_survival_curve_and_borel_cantelli() -> None:
    print("\n=== Study 34: Exact 2-Adic Stopping-Time Survival Curve & Borel-Cantelli Summability (Doc 37) ===")
    info = verify_survival_curve_and_borel_cantelli()
    print(f"  Exact S(1..10) counts           : {info['counts_1_to_10']} (ok={info['counts_ok']}, monotone={info['monotone_ok']})")
    print(f"  Exact staircase plateaus        : D in {info['plateaus_1_to_10']}")
    print(f"  Borel-Cantelli 9^13 < 2^42      : {info['cert_9_13_lt_2_42']}, geom_sum(<1/8)={info['geom_sum_ok']}")


def study_archimedean_slice_and_mod65536() -> None:
    print("\n=== Study 35: Archimedean Slice Propagation, Mod-65536 Pruned Sieve & Sharp Horizons (Doc 38) ===")
    info = verify_archimedean_slice_and_mod65536_sieve()
    print(f"  2-Adic cylinder propagation     : {info['cylinder_checks']} checks (ok={info['cylinder_prop_ok']})")
    print(f"  Pruned staircase S(11..16)      : {info['counts_11_to_16']} (ok={info['counts_11_to_16_ok']}, equiv={info['pruned_equiv_ok']})")
    print(f"  Exact plateaus D in 1..16       : {info['plateaus_1_to_16']}")
    print(f"  Mod-65536 & Mod-196608 sieves   : {info['surv_mod_65536']}/65536 ({info['elim_pct_65536']}% elim), {info['surv_mod_196608']}/196608 ({info['elim_pct_196608']}% elim)")
    print(f"  Sharp Archimedean horizons      : D_*(10)={info['horizon_B10']} (x={info['witness_B10']}, ok={info['sharp_B10_ok']}), D_*(16)={info['horizon_B16']} (x={info['witness_B16']}, ok={info['sharp_B16_ok']})")


def main() -> None:
    parser = argparse.ArgumentParser(description="Run frontier Collatz studies (Monographs 06-38).")
    parser.add_argument(
        "study",
        nargs="?",
        default="all",
        choices=(
            "all",
            "tao",
            "mgf",
            "cycles",
            "stabilize",
            "omega",
            "m6",
            "doeblin",
            "repunit-drop",
            "arbitrary",
            "records",
            "korec793",
            "deep-repunits",
            "denom",
            "christoffel",
            "renorm",
            "m91",
            "matrix-abc",
            "m93",
            "iet2",
            "symbolic",
            "height-slice",
            "global-diophantine",
            "divergent-moments",
            "growth-mod12",
            "fast-divergent",
            "entropy-debruijn",
            "entropy-tree",
            "sharp-entropy",
            "affine-peaks",
            "peak-sieve",
            "cross-bridges",
            "kraft-tree",
            "mod1024-sieve",
            "survival-curve",
            "slice-mod65536",
        ),
    )
    args = parser.parse_args()
    if args.study in ("all", "tao"):
        study_tao_duality()
    if args.study in ("all", "mgf"):
        study_mgf_and_density()
    if args.study in ("all", "cycles"):
        study_dual_cycles()
    if args.study in ("all", "stabilize"):
        study_2adic_stabilization()
    if args.study in ("all", "omega"):
        study_omega_lower_bounds()
    if args.study in ("all", "m6"):
        study_m1_to_6_global()
    if args.study in ("all", "doeblin"):
        study_3adic_doeblin()
    if args.study in ("all", "repunit-drop"):
        study_repunit_post_peak_collapse()
    if args.study in ("all", "arbitrary"):
        study_arbitrary_m_and_sensitivity()
    if args.study in ("all", "records"):
        study_record_cycles()
    if args.study in ("all", "korec793"):
        study_sharp_korec_793()
    if args.study in ("all", "deep-repunits"):
        study_omega_and_deep_repunits()
    if args.study in ("all", "denom"):
        study_cycle_denom_arithmetic()
    if args.study in ("all", "christoffel"):
        study_stern_brocot_christoffel()
    if args.study in ("all", "renorm"):
        study_stern_brocot_renormalization()
    if args.study in ("all", "m91"):
        study_world_record_m91()
    if args.study in ("all", "matrix-abc"):
        study_matrix_modular_and_abc()
    if args.study in ("all", "m93"):
        study_world_record_m93()
    if args.study in ("all", "iet2"):
        study_iet2_localized()
    if args.study in ("all", "symbolic"):
        study_symbolic_delocalization()
    if args.study in ("all", "height-slice"):
        study_height_slice_uncertainty()
    if args.study in ("all", "global-diophantine"):
        study_global_bivariate_diophantine()
    if args.study in ("all", "divergent-moments"):
        study_divergent_complexity_and_moments()
    if args.study in ("all", "growth-mod12"):
        study_growth_complexity_and_mod12()
    if args.study in ("all", "fast-divergent"):
        study_fast_growing_divergent_barriers()
    if args.study in ("all", "entropy-debruijn"):
        study_entropy_contraction_and_debruijn()
    if args.study in ("all", "entropy-tree"):
        study_fast_growth_entropy_and_reverse_tree()
    if args.study in ("all", "sharp-entropy"):
        study_sharp_entropy_multiplicity_and_reverse_tree()
    if args.study in ("all", "affine-peaks"):
        study_affine_drift_contraction_and_peaks()
    if args.study in ("all", "peak-sieve"):
        study_peak_valley_rigidity_and_tail_sieve()
    if args.study in ("all", "cross-bridges"):
        study_cross_field_bridges_and_2adic_isometry()
    if args.study in ("all", "kraft-tree"):
        study_constructive_closure_and_kraft_tree()
    if args.study in ("all", "mod1024-sieve"):
        study_kernel_affine_sieve_and_mod1024()
    if args.study in ("all", "survival-curve"):
        study_survival_curve_and_borel_cantelli()
    if args.study in ("all", "slice-mod65536"):
        study_archimedean_slice_and_mod65536()


if __name__ == "__main__":
    main()
