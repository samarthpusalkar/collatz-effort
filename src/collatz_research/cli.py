"""Unified command-line interface for exploring Collatz structural models."""

from __future__ import annotations

import argparse
import sys

from .binary_algebra import synthesize_3x
from .core import collatz_odd_orbit, decompose_blocks, popcount
from .decomposition import decompose_unshifted_collatz, recursive_phase_summary
from .lattice import (
    canonical_lattice_point,
    lattice_collapse_value,
    lattice_countdown_path,
    odd_matrix_coordinates,
)
from .phase_dynamics import (
    doeblin_contraction_mod3r,
    evaluate_dual_lattice_cycle,
    lattice_phase_orbit,
    lattice_phase_stationary_mod3r,
    max_primitive_fourier_coeff,
    mersenne_power_post_peak_collapse,
    sign_and_constant_sensitivity_cycles,
    syracuse_stationary_mod3r,
    two_adic_post_decay_v2_sequence,
    two_adic_quarter_log3,
    v3,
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
from .waves import (
    binomial_carry_trace,
    isolated_window_period,
    isolated_window_state,
    solve_repunit_diophantine,
)


def cmd_trace(args: argparse.Namespace) -> None:
    n = args.number
    orbit = collatz_odd_orbit(n)
    print(f"Collatz odd-to-odd structural trace for n = {n} (odd start = {orbit[0][0]})")
    print("=" * 84)
    print(f"{'step':>4}  {'value':>10}  {'binary':>24}  {'rk':>3}  {'tz':>3}  {'pop':>4}  blocks / gaps")
    print("-" * 84)
    for idx, (val, tz) in enumerate(orbit):
        decomp = decompose_blocks(val)
        bstr = bin(val)[2:]
        if len(bstr) > 24:
            bstr = bstr[:10] + "..." + bstr[-11:]
        print(
            f"{idx:4d}  {val:10d}  {bstr:>24}  {decomp.rk:3d}  {tz:3d}  {popcount(val):4d}  "
            f"B={decomp.lengths} G={list(decomp.gaps)}"
        )
    print("=" * 84)
    print(f"Total odd steps to 1: {len(orbit) - 1}")


def cmd_lattice(args: argparse.Namespace) -> None:
    t = args.number
    pt = canonical_lattice_point(t)
    path = lattice_countdown_path(t)
    h_val = lattice_collapse_value(pt.x, pt.y)
    row, col = odd_matrix_coordinates(t)
    print(f"Lattice & Matrix Analysis for t = {t} ({bin(t)[2:]})")
    print("=" * 72)
    print(f"  2020 Lattice g(x, -y) = 2^x(y + 1) - 1:")
    print(f"    Canonical coordinate : (x={pt.x}, -y=-{pt.y})  [rk = {pt.x}, Delta_y = {pt.row_jump}]")
    print(f"    Collapse H(x, -y)    : 3^{pt.x} * ({pt.y} + 1) - 1 = {h_val} (in {2 * pt.x} standard steps)")
    print(f"    Countdown path       :")
    for step_idx, p in enumerate(path):
        print(f"      step {step_idx:2d}: (x={p.x:2d}, -y=-{p.y:<8d}) -> {p.value}")
    print(f"\n  2-Adic Odd-Part Matrix M(r, c) = (2r + 1) * 2^c:")
    print(f"    Unique cell          : row r = {row} (odd part {2 * row + 1}), col c = {col} (2^{col})")


def cmd_3x(args: argparse.Namespace) -> None:
    x = args.number
    bd = synthesize_3x(x)
    width = max(bd.final_sum.bit_length(), 1)
    print(f"Parallel Binary Carry Breakdown of 3 * {x} = {3 * x}")
    print("=" * 72)
    print(f"  x               = {x:0{width}b}")
    print(f"  partial_sum     = {bd.partial_sum:0{width}b}")
    print(f"  first_carry     = {bd.first_order_carry:0{width}b}")
    print(f"  carry_collision = {bd.carry_collision:0{width}b}")
    print(f"  second_sum      = {bd.second_sum:0{width}b}")
    print(f"  second_carry    = {bd.second_carry:0{width}b}")
    print(f"  final_sum (3x)  = {bd.final_sum:0{width}b}  (matches 3*x: {bd.final_sum == 3 * x})")


def cmd_repunit(args: argparse.Namespace) -> None:
    k = args.k
    sol = solve_repunit_diophantine(k)
    print(f"Repunit Analysis for R_{k} = 2^{k} - 1 = {(1 << k) - 1}")
    print("=" * 72)
    print(f"  Decay phase (Theorem 5.1)   : 2*{k} = {2 * k} standard steps -> 3^{k} - 1 = {3**k - 1}")
    print(f"  Initial valuation tau_1     : {sol.taus[0]}")
    print(f"  Diophantine root M          : {sol.M}")
    print(f"  Post-decay even divisions   : {sol.cumulative_evens_after_decay}")
    print(f"  Total standard steps to 1   : {sol.total_standard_steps} ({sol.total_odd_steps} odd)")
    if args.phases:
        print("\n  Phase decomposition:")
        for ph in recursive_phase_summary((1 << k) - 1, max_phases=10):
            print(
                f"    Phase {ph['phase']:2d}: start={ph['start_val']} (rk={ph['start_rk']}) "
                f"-> countdown {ph['countdown_steps']} -> rk1={ph['rk1_val']} "
                f"(/2^{ph['event_tz']}) -> {ph['post_val']}"
            )


def cmd_window(args: argparse.Namespace) -> None:
    k, l = args.k, args.l
    period = isolated_window_period(l)
    print(f"Isolated Non-rk Window Analysis: k={k}, l={l} (restriction l <= k holds: {l <= k})")
    print(f"Predicted 100%-ones period: t = {period}")
    print("-" * 76)
    for t in [1, max(1, period - 1), period, period + 1]:
        val = isolated_window_state(k, l, t)
        ones = popcount(val)
        density = 100.0 * ones / l
        marker = "  <-- 100% ALL 1s" if ones == l else ""
        print(f"  t = {t:<32d} | ones = {ones:3d}/{l:<3d} ({density:5.1f}%){marker}")


def cmd_binom(args: argparse.Namespace) -> None:
    s = args.s
    rows = binomial_carry_trace(s)
    print(f"Binomial Carry Resolution for 3^{s} = (2 + 1)^{s} = {3**s}")
    print("-" * 66)
    print(f"{'2^j':>5}  {'C(s,j)':>10}  {'carry_in':>10}  {'total':>10}  {'bit':>5}  {'carry_out':>10}")
    print("-" * 66)
    for r in rows:
        print(
            f"2^{r['power']:<3d}  {r['binomial_coeff']:10d}  {r['carry_in']:10d}  "
            f"{r['total']:10d}  {r['bit']:5d}  {r['carry_out']:10d}"
        )
    bits_msb = "".join(str(r["bit"]) for r in reversed(rows))
    print("-" * 66)
    print(f"Binary 3^{s} = {bits_msb}  (popcount = {popcount(3**s)})")


def cmd_decomp(args: argparse.Namespace) -> None:
    res = decompose_unshifted_collatz(args.number, args.steps)
    print(f"Unshifted Multi-Block Decomposition: x={res.start_odd}, steps={res.steps}")
    print(f"  non_rf * 3^t = {res.non_rf_sum} * 3^{res.steps} = {res.non_rf_evolved}")
    print(f"  rf_evolved   = {res.rf_evolved}")
    print(f"  U_t          = {res.unshifted_total}")
    print(f"  C^(t)(x)     = {res.trimmed_value}  (stripped 2^{res.trailing_zeros})")


def cmd_phase(args: argparse.Namespace) -> None:
    orbit = lattice_phase_orbit(args.number)
    print(f"Lattice Phase Orbit P^(m)(t) for n = {args.number}")
    print("=" * 90)
    print(f"{'phase':>5}  {'t_i':>10}  {'x=rk':>4}  {'y':>8}  {'H_i':>12}  {'l':>3}  {'t_{i+1}':>10}  v3(H+1) == v2+v3")
    print("-" * 90)
    for idx, st in enumerate(orbit, 1):
        lhs_v3 = v3(st.collapse_peak + 1)
        rhs_v3 = st.x + v3(st.start_odd + 1)
        print(
            f"{idx:5d}  {st.start_odd:10d}  {st.x:4d}  {st.y:8d}  {st.collapse_peak:12d}  "
            f"{st.halvings:3d}  {st.next_odd:10d}  {lhs_v3} == {rhs_v3}"
        )
    print("=" * 90)
    print(f"Total lattice phases to 1: {len(orbit)}")


def cmd_tao_duality(args: argparse.Namespace) -> None:
    r = args.r
    mod = 3**r
    pi_syr = syracuse_stationary_mod3r(r)
    pi_lat = lattice_phase_stationary_mod3r(r)
    exact_match = all(pi_lat[a] == pi_syr[(2 * a) % mod] for a in pi_lat)
    f_syr = max_primitive_fourier_coeff(pi_syr, r)
    f_lat = max_primitive_fourier_coeff(pi_lat, r)
    print(f"Exact 3-Adic Half-Shift Duality on (Z / 3^{r} Z)* (modulus = {mod}, units = {len(pi_lat)})")
    print("=" * 78)
    print(f"  Exact rational match pi_LatP(a) == pi_Syr(2a mod 3^{r}) : {exact_match}")
    print(f"  Max primitive Fourier |F_Syr|                          : {f_syr:.10f}")
    print(f"  Max primitive Fourier |F_LatP|                         : {f_lat:.10f}")
    if r <= 2:
        print("\n  Exact rational probabilities:")
        for a in sorted(pi_lat):
            print(f"    a={a:2d}: pi_LatP(a) = {str(pi_lat[a]):>12s}   |   pi_Syr(2a mod {mod}) = {pi_syr[(2*a)%mod]}")


def cmd_cycle(args: argparse.Namespace) -> None:
    pairs: list[tuple[int, int]] = []
    for tok in args.phases:
        k_str, l_str = tok.split(",")
        pairs.append((int(k_str), int(l_str)))
    sol = evaluate_dual_lattice_cycle(pairs)
    print(f"Dual Lattice m-Cycle Evaluation for phases = {list(sol.phases)}")
    print("=" * 72)
    print(f"  Total K = {sol.K}, L = {sol.L}, S = K + L = {sol.K + sol.L}")
    print(f"  Denominator 2^(K+L) - 3^K = {sol.denominator}")
    print(f"  Dual Lattice RHS          = {sol.dual_rhs}")
    print(f"  y_0 + 1                   = {sol.y0_plus_1}")
    print(f"  t_0 = 2^k0*(y_0 + 1) - 1  = {sol.t0}  (integer cycle: {sol.is_integer_cycle})")


def cmd_log3(args: argparse.Namespace) -> None:
    u = args.u
    prec = args.bits
    val = two_adic_quarter_log3(prec, u=u)
    seq = two_adic_post_decay_v2_sequence(u=u, precision_bits=prec)
    print(f"2-Adic Post-Decay Stabilization Limit (u/4)*log_2(3) for u={u} ({prec}-bit precision)")
    print("=" * 78)
    print(f"  (u/4)*log_2(3) mod 2^{prec} = {val}")
    print(f"  Residue mod 16             = {val % 16}")
    print(f"  Universal post-decay v2s   = {seq}")
    print(f"  Cumulative divisions covered = {sum(seq)} ({len(seq)} odd steps)")


def cmd_steiner(_args: argparse.Namespace) -> None:
    cert = verify_convergent_1cycle_certificate()
    print("Pure-Integer Convergent-Determinant 1-Cycle Certificate (Theorems 7.3 & 7.4)")
    print("=" * 78)
    for k, v in cert.items():
        print(f"  {k:<28s}: {v}")


def cmd_m_cycles(_args: argparse.Namespace) -> None:
    cert = verify_m1_to_6_global_certificate()
    print("Pure-Integer Global m-Cycle Exclusion Certificate for 1 <= m <= 6 (Theorems 9.3 & 9.4)")
    print("=" * 84)
    for k, v in cert.items():
        print(f"  {k:<34s}: {v}")


def cmd_doeblin(args: argparse.Namespace) -> None:
    info = doeblin_contraction_mod3r(args.r)
    print(f"3-Adic Doeblin Spectral Gap & Eisenstein Contraction on (Z / 3^{args.r} Z)* (Theorems 10.1–10.3)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<30s}: {v}")


def cmd_repunit_drop(args: argparse.Namespace) -> None:
    info = mersenne_power_post_peak_collapse(args.steps, u=args.u)
    print(f"Universal 2-Adic Post-Peak Collapse for 2^(2^a * {args.u}) - 1 (Theorem 11.3)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<26s}: {v}")


def cmd_arbitrary_cycles(_args: argparse.Namespace) -> None:
    bounds = verify_arbitrary_m_cycle_bounds()
    sens = sign_and_constant_sensitivity_cycles()
    print("Universal Arbitrary-m Cycle Bounds & Sign/Constant Sensitivity (Theorems 12.1 & 12.2)")
    print("=" * 84)
    for k, v in bounds.items():
        print(f"  {k:<34s}: {v}")
    print("\n  Explicit positive cycles proving Sign & Constant Sensitivity:")
    for name, cycs in sens.items():
        print(f"    {name}: {cycs}")


def cmd_record_cycles(_args: argparse.Namespace) -> None:
    cert = verify_record_cycle_certificates()
    print("192-Bit Certified Record Cycle Exclusions: Hercher 186.26B & Global m<=77/82 (Doc 13)")
    print("=" * 84)
    for k, v in cert.items():
        print(f"  {k:<32s}: {v}")


def cmd_korec_793(_args: argparse.Namespace) -> None:
    cert = verify_sharp_korec_793_certificate()
    print("Sharp Korec theta=793/1000=0.793 & Sub-Polynomial Cascade Milestones (Doc 14)")
    print("=" * 84)
    for k, v in cert.items():
        print(f"  {k:<26s}: {v}")


def cmd_deep_repunits(_args: argparse.Namespace) -> None:
    info = verify_omega_and_deep_repunits()
    print("omega(3^s)>=4 Classification, >63.09% Floor & Ultra-Deep Repunit Collapse (Doc 15)")
    print("=" * 84)
    print(f"  omega(3^s) <= 3 for 0..500        : {info['omega_le3_classification_0_to_500']}")
    print(f"  density 6309/10000 (floor 100k)   : {info['density_6309_floor_100k_ok']}")
    for row in info["deep_repunit_collapses"]:
        print(
            f"  u={row['u']}, N={row['n_steps']:3d} (all a >= {row['valid_for_all_a_ge']:3d}): "
            f"K={row['odd_steps']:3d}, collapse factor > {row['collapse_factor']:.3e}x"
        )


def cmd_denom_lock(_args: argparse.Namespace) -> None:
    info = verify_cycle_denominator_arithmetic()
    print("Gersonides Twin, Mod-24 Denominator Lock & 21.69B-Digit Threshold (Doc 16)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<34s}: {v}")


def cmd_christoffel(_args: argparse.Namespace) -> None:
    info = verify_stern_brocot_christoffel()
    print("Stern-Brocot SL_2(Z) Determinant, Christoffel Coprimality & Extremality (Doc 17)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<38s}: {v}")


def cmd_renorm(_args: argparse.Namespace) -> None:
    info = verify_stern_brocot_renormalization()
    print("Stern-Brocot Renormalized 2-Block & r-Block Exclusions up to r<=4000 (Doc 18)")
    print("=" * 84)
    print(f"  two_block_identity_ok             : {info['two_block_identity_ok']}")
    print(f"  all_renormalized_exclusions_ok    : {info['all_renormalized_exclusions_ok']}")
    for row in info["instantiations"]:
        print(
            f"  {row['pair']:<20s}  p={row['p']:3d}  k={row['k']:2d}  "
            f"r<={row['max_r_excluded']:4d}  margin={row['margin_ratio']:.3f}x  ok={row['ok']}"
        )


def cmd_m91_record(_args: argparse.Namespace) -> None:
    info = verify_world_record_m91_shells()
    print("World-Record s-Arc Shell Partitions: m<=88 (2^68), m<=91 (2^71) & m=92 Ceiling (Doc 19)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<34s}: {v}")


def cmd_matrix_mod_abc(_args: argparse.Namespace) -> None:
    info = verify_matrix_modular_and_abc_barriers()
    print("Cycle Matrix M*x=1, SNF Cokernel, Mod-5/7 Laws & Explicit ABC Barriers (Doc 20)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<36s}: {v}")


def cmd_m93_record(args: argparse.Namespace) -> None:
    info = verify_iterated_double_step_world_record(
        verify_extended_levels=getattr(args, "extended", False)
    )
    print("Iterated 2-Adic Double-Step Tower & World-Record m<=93 / m<=96 (Doc 21)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<40s}: {v}")


def cmd_iet2_localized(args: argparse.Namespace) -> None:
    info = verify_iet2_and_localized_christoffel(max_k=getattr(args, "max_k", 24))
    print("2-IET Rigidity xMax>=2*tMin+3, Zero-Barina 1-Swap & 2B-Window Exclusions (Doc 22)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_symbolic_delocalization(args: argparse.Namespace) -> None:
    info = verify_symbolic_complexity_and_delocalization(max_k=getattr(args, "max_k", 24))
    print("Symbolic Complexity, Global Delocalization & Rotated Stern-Brocot Laws (Doc 23)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_height_slice(_args: argparse.Namespace) -> None:
    info = verify_height_slice_and_uncertainty()
    print("Height-Slice Local Complexity, Multi-Valley & Uncertainty Principle (Doc 24)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_global_diophantine(args: argparse.Namespace) -> None:
    info = verify_global_bivariate_diophantine(max_depth=args.max_depth)
    print("Global Bivariate & (p, q)-adic Diophantine Equations (Doc 25)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_divergent_moments(_args: argparse.Namespace) -> None:
    info = verify_divergent_complexity_and_cycle_moments()
    print("Divergent-Orbit Symbolic Complexity, 2-Adic Return-Defect & Cycle Moments (Doc 26)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_growth_mod12(_args: argparse.Namespace) -> None:
    info = verify_growth_complexity_and_mod12()
    print("Growth-Complexity Uncertainty, (p,q)-Adic Injectivity & Mod-12 Cycle Laws (Doc 27)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_fast_divergent(_args: argparse.Namespace) -> None:
    info = verify_fast_growing_divergent_barriers()
    print("Unconditional Barriers Against Fast-Growing Divergent Orbits (Doc 28)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_entropy_debruijn(_args: argparse.Namespace) -> None:
    info = verify_entropy_contraction_and_debruijn()
    print("Entropy-Contraction Duality & De Bruijn Right-Special Rigidity (Doc 29)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_entropy_tree(_args: argparse.Namespace) -> None:
    info = verify_fast_growth_entropy_and_reverse_tree()
    print("Fast-Growth Entropy Ceiling & Syracuse Reverse-Tree Coalescence (Doc 30)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_sharp_entropy(_args: argparse.Namespace) -> None:
    info = verify_sharp_entropy_multiplicity_and_reverse_tree()
    print("Sharp H_2(log_3 2) Multiplicity & Complete Syracuse Reverse-Tree Geometry (Doc 31)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_affine_peaks(_args: argparse.Namespace) -> None:
    info = verify_affine_drift_contraction_and_peaks()
    print("Exact Affine Drift, Floor-Free 2-Adic Density & Peak/Valley Mod-12 Laws (Doc 32)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_peak_sieve(_args: argparse.Namespace) -> None:
    info = verify_peak_valley_rigidity_and_tail_sieve()
    print("Peak-Valley Ascent Rigidity, Cycle Extrema & Mod-32/Mod-96 Tail-Min Sieve (Doc 33)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_cross_bridges(_args: argparse.Namespace) -> None:
    info = verify_cross_field_bridges_and_2adic_isometry()
    print("2-Adic Isometry, Cyclic-Shift Prime Ideal & Cross-Field Diophantine Bridges (Doc 34)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_kraft_tree(_args: argparse.Namespace) -> None:
    info = verify_constructive_closure_and_kraft_tree()
    print("Constructive ReachesOne Closure, Mod-32 Reduction & Kraft Stopping Tree (Doc 35)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_mod1024_sieve(_args: argparse.Namespace) -> None:
    info = verify_kernel_affine_sieve_and_mod1024_reduction()
    print("Pure-Kernel Mod-1024 (93.75%) & Mod-3072 (95.83%) Constructive Sieves (Doc 36)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_survival_curve(_args: argparse.Namespace) -> None:
    info = verify_survival_curve_and_borel_cantelli()
    print("Exact 2-Adic Stopping-Time Survival Curve & Borel-Cantelli Summability (Doc 37)")
    print("=" * 84)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def cmd_slice_mod65536(_args: argparse.Namespace) -> None:
    info = verify_archimedean_slice_and_mod65536_sieve()
    print("Archimedean Slice Propagation, Mod-65536 (96.77%) Pruned Sieve & Sharp Horizons (Doc 38)")
    print("=" * 88)
    for k, v in info.items():
        print(f"  {k:<32s}: {v}")


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="collatz-research",
        description="Collatz structural dynamics, lattice geometry, carry algebra, and wave analysis.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_trace = sub.add_parser("trace", help="Trace odd-to-odd binary structural orbit of n.")
    p_trace.add_argument("number", type=int)
    p_trace.set_defaults(func=cmd_trace)

    p_lat = sub.add_parser("lattice", help="Show 2020 lattice coordinates, countdown path, and odd-part matrix cell.")
    p_lat.add_argument("number", type=int)
    p_lat.set_defaults(func=cmd_lattice)

    p_3x = sub.add_parser("3x", help="Show parallel binary carry synthesis of 3*x.")
    p_3x.add_argument("number", type=int)
    p_3x.set_defaults(func=cmd_3x)

    p_rep = sub.add_parser("repunit", help="Analyze repunit 2^k - 1 via decay & 2-adic Diophantine encoding.")
    p_rep.add_argument("k", type=int)
    p_rep.add_argument("--phases", action="store_true", help="Also display countdown phase breakdown.")
    p_rep.set_defaults(func=cmd_repunit)

    p_win = sub.add_parser("window", help="Evaluate isolated non-rk window periodicity via modular exponentiation.")
    p_win.add_argument("k", type=int)
    p_win.add_argument("l", type=int)
    p_win.set_defaults(func=cmd_window)

    p_bin = sub.add_parser("binom", help="Show Pascal's triangle carry-resolution table for 3^s.")
    p_bin.add_argument("s", type=int)
    p_bin.set_defaults(func=cmd_binom)

    p_dec = sub.add_parser("decomp", help="Run unshifted block decomposition (Theorem 4.2) for x over t steps.")
    p_dec.add_argument("number", type=int)
    p_dec.add_argument("steps", type=int)
    p_dec.set_defaults(func=cmd_decomp)

    p_ph = sub.add_parser("phase", help="Trace the Lattice Phase Map P(t) and verify (2,3)-adic conservation (Theorem 6.1).")
    p_ph.add_argument("number", type=int)
    p_ph.set_defaults(func=cmd_phase)

    p_tao = sub.add_parser("tao-duality", help="Verify exact rational half-shift duality pi_LatP(a) = pi_Syr(2a) mod 3^r (Theorem 6.6).")
    p_tao.add_argument("r", type=int, nargs="?", default=2)
    p_tao.set_defaults(func=cmd_tao_duality)

    p_cyc = sub.add_parser("cycle", help="Evaluate the Dual Lattice m-Cycle Equation for phases k,l ... (Theorem 7.1).")
    p_cyc.add_argument("phases", nargs="+", help="Phase pairs formatted as k,l (e.g. 4,1 3,3)")
    p_cyc.set_defaults(func=cmd_cycle)

    p_l3 = sub.add_parser("log3", help="Compute 2-adic limit (u/4)*log_2(3) and universal post-decay v2 sequence (Theorem 8.1).")
    p_l3.add_argument("u", type=int, nargs="?", default=1)
    p_l3.add_argument("--bits", type=int, default=64)
    p_l3.set_defaults(func=cmd_log3)

    p_st = sub.add_parser("steiner", help="Verify the convergent-determinant 1-cycle exclusion certificate up to k=15600.")
    p_st.set_defaults(func=cmd_steiner)

    p_mc = sub.add_parser("m-cycles", help="Verify the global m-cycle exclusion certificate for 1 <= m <= 6 (Theorems 9.3–9.4).")
    p_mc.set_defaults(func=cmd_m_cycles)

    p_db = sub.add_parser("doeblin", help="Verify 3-adic Doeblin spectral gap & Eisenstein contraction mod 3^r (Theorems 10.1–10.3).")
    p_db.add_argument("r", type=int, nargs="?", default=2)
    p_db.set_defaults(func=cmd_doeblin)

    p_rd = sub.add_parser("repunit-drop", help="Compute universal 2-adic post-peak collapse for 2^(2^a*u)-1 (Theorem 11.3).")
    p_rd.add_argument("steps", type=int, nargs="?", default=63)
    p_rd.add_argument("--u", type=int, default=1)
    p_rd.set_defaults(func=cmd_repunit_drop)

    p_ac = sub.add_parser("arbitrary-cycles", help="Verify arbitrary-m cycle length bounds & sign/constant sensitivity (Theorems 12.1–12.2).")
    p_ac.set_defaults(func=cmd_arbitrary_cycles)

    p_rc = sub.add_parser("record-cycles", help="Verify 192-bit Hercher 186.26B record & global m<=77/82 exclusions (Doc 13).")
    p_rc.set_defaults(func=cmd_record_cycles)

    p_k7 = sub.add_parser("korec-793", help="Verify sharp Korec theta=0.793 & sub-polynomial cascade milestones (Doc 14).")
    p_k7.set_defaults(func=cmd_korec_793)

    p_dr = sub.add_parser("deep-repunits", help="Verify omega(3^s)>=4, >63.09%% density & N=255 repunit collapses (Doc 15).")
    p_dr.set_defaults(func=cmd_deep_repunits)

    p_dl = sub.add_parser("denom-lock", help="Verify Gersonides twin, Mod-24 cycle denominator lock & 21.69B-digit bound (Doc 16).")
    p_dl.set_defaults(func=cmd_denom_lock)

    p_ch = sub.add_parser("christoffel", help="Verify Stern-Brocot determinant law, Christoffel coprimality & extremality (Doc 17).")
    p_ch.set_defaults(func=cmd_christoffel)

    p_rn = sub.add_parser("renorm", help="Verify Stern-Brocot 2-block & r-block renormalized exclusions up to r<=4000 (Doc 18).")
    p_rn.set_defaults(func=cmd_renorm)

    p_m91 = sub.add_parser("m91-record", help="Verify world-record s-arc shells m<=88 (2^68), m<=91 (2^71) & m=92 ceiling (Doc 19).")
    p_m91.set_defaults(func=cmd_m91_record)

    p_ma = sub.add_parser("matrix-abc", help="Verify cycle matrix M*x=1, SNF cokernel, mod-5/7 invariants & ABC barrier (Doc 20).")
    p_ma.set_defaults(func=cmd_matrix_mod_abc)

    p_m93 = sub.add_parser("m93-record", help="Verify Iterated Double-Step Tower & NEW world record m<=93 (2^71) / m<=90 (2^68) (Doc 21).")
    p_m93.add_argument("--extended", action="store_true", help="Also exhaustively verify extended 5-level m<=96 tables B=184,289,455 (~50s).")
    p_m93.set_defaults(func=cmd_m93_record)

    p_iet = sub.add_parser("iet2-localized", help="Verify 2-IET Rigidity xMax>=2*tMin+3, Zero-Barina 1-Swap & 2B-Window Christoffel exclusions (Doc 22).")
    p_iet.add_argument("--max-k", type=int, default=24, help="Max coprime K for exhaustive 1-swap & W-window residue verification.")
    p_iet.set_defaults(func=cmd_iet2_localized)

    p_sym = sub.add_parser("symbolic-delocalization", help="Verify Complexity <=2.70*L+200M, Macro W>(4/7)K, Global Hamming >300k, xMax>2*tMin+8M & Rotated SB Dets (Doc 23).")
    p_sym.add_argument("--max-k", type=int, default=24, help="Max coprime K for exhaustive rotated Stern-Brocot determinant verification.")
    p_sym.set_defaults(func=cmd_symbolic_delocalization)

    p_hs = sub.add_parser("height-slice", help="Verify Height-Slice Local Complexity, Multi-Valley 4/5/6-IET, Uncertainty Principle & Syracuse Complexity (Doc 24).")
    p_hs.set_defaults(func=cmd_height_slice)

    p_gd = sub.add_parser("global-diophantine", help="Verify Global Bivariate SB Determinants, (p,q)-Christoffel GCDs, Even Catalan-Pillai & (p,q)-Affine Laws (Doc 25).")
    p_gd.add_argument("--max-depth", type=int, default=5, help="Max Stern-Brocot tree depth for bivariate determinant verification.")
    p_gd.set_defaults(func=cmd_global_diophantine)

    p_dm = sub.add_parser("divergent-moments", help="Verify Divergent-Orbit Complexity >=1.70*L, 2-Adic Return-Defect & Cycle Moment/Mass-Concentration Laws (Doc 26).")
    p_dm.set_defaults(func=cmd_divergent_moments)

    p_gm = sub.add_parser("growth-mod12", help="Verify Divergent Growth-Complexity Uncertainty, (p,q)-Adic Injectivity, Mod-12 Transitions & High-Altitude Compression (Doc 27).")
    p_gm.set_defaults(func=cmd_growth_mod12)

    p_fd = sub.add_parser("fast-divergent", help="Verify Odd-Run Ceiling, Floor-Bounded Fast-Growth Density, 2-Adic Chernoff Extinction & <=1-Even-Step Exclusion (Doc 28).")
    p_fd.set_defaults(func=cmd_fast_divergent)

    p_ed = sub.add_parser("entropy-debruijn", help="Verify Entropy-Contraction Duality, De Bruijn Right-Special v2=L/3^K Rigidity & Sliding-Window Birkhoff Conservation (Doc 29).")
    p_ed.set_defaults(func=cmd_entropy_debruijn)

    p_et = sub.add_parser("entropy-tree", help="Verify Fast-Growth Entropy Ceilings, Telescoping Branching & Syracuse Reverse-Tree 4x+1 Coalescence (Doc 30).")
    p_et.set_defaults(func=cmd_entropy_tree)

    p_se = sub.add_parser("sharp-entropy", help="Verify Homogeneous Stirling-Chernoff Multiplicity, Sharp 0.9503 ln 2 Descent Threshold & Complete Reverse-Tree Bijection (Doc 31).")
    p_se.set_defaults(func=cmd_sharp_entropy)

    p_ap = sub.add_parser("affine-peaks", help="Verify Exact Affine Drift Envelope, Floor-Free 2-Adic Contraction Density, 3-Adic Ergodicity & Peak/Valley Mod-12 Laws (Doc 32).")
    p_ap.set_defaults(func=cmd_affine_peaks)

    p_ps = sub.add_parser("peak-sieve", help="Verify Peak-Valley Ascent Rigidity, Cycle Global-Extrema Conservation & Mod-32/Mod-96 Tail-Min Sieve (Doc 33).")
    p_ps.set_defaults(func=cmd_peak_sieve)

    p_cb = sub.add_parser("cross-bridges", help="Verify Exact 2-Adic Isometry, Cyclic-Shift Prime Ideal, Refined Altitude Ceilings & Diophantine Squeeze (Doc 34).")
    p_cb.set_defaults(func=cmd_cross_bridges)

    p_kt = sub.add_parser("kraft-tree", help="Verify Constructive ReachesOne Closure Algebra, Closed-Form Families, Mod-32 Reduction & Kraft Stopping Tree (Doc 35).")
    p_kt.set_defaults(func=cmd_kraft_tree)

    p_m1024 = sub.add_parser("mod1024-sieve", help="Verify Pure-Kernel Affine Stopping Sieve, Mod-1024 (93.75%%) & Mod-3072 (95.83%%) Sieves & Base 1..1023 (Doc 36).")
    p_m1024.set_defaults(func=cmd_mod1024_sieve)

    p_sc = sub.add_parser("survival-curve", help="Verify Exact 2-Adic Stopping-Time Survival Curve S(D), Borel-Cantelli 9^-m Decay & Measure-Zero Barrier (Doc 37).")
    p_sc.set_defaults(func=cmd_survival_curve)

    p_sm = sub.add_parser("slice-mod65536", help="Verify Archimedean Cylinder Propagation, Pruned Mod-65536 (96.77%%) / Mod-196608 (97.85%%) Sieves & Sharp Horizons D_*(10)=81, D_*(16)=135 (Doc 38).")
    p_sm.set_defaults(func=cmd_slice_mod65536)

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    args.func(args)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
