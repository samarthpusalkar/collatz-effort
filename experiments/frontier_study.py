"""Reproducible computational studies for Monographs 06-08 (Phase Ergodicity, Tao Duality, Dual Cycles, 2-Adic Stabilization).

Usage:
    PYTHONPATH=src python3 experiments/frontier_study.py [all|tao|mgf|cycles|stabilize|omega]
"""

from __future__ import annotations

import argparse
import math

from collatz_research import (
    bad_parity_count,
    evaluate_dual_lattice_cycle,
    lattice_phase_mgf,
    lattice_phase_stationary_mod3r,
    max_primitive_fourier_coeff,
    popcount,
    post_decay_odd,
    syracuse_stationary_mod3r,
    two_adic_post_decay_v2_sequence,
    two_adic_quarter_log3,
    v2,
    verify_convergent_1cycle_certificate,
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


def main() -> None:
    parser = argparse.ArgumentParser(description="Run frontier Collatz studies (Monographs 06-08).")
    parser.add_argument(
        "study",
        nargs="?",
        default="all",
        choices=("all", "tao", "mgf", "cycles", "stabilize", "omega"),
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


if __name__ == "__main__":
    main()
