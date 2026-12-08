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

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    args.func(args)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
