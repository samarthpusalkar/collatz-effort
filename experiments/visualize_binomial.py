"""Visualize the binomial expansion 3^S = (2 + 1)^S = sum C(S, i) * 2^i and its binary carry sweep.

Usage:
    PYTHONPATH=src python3 experiments/visualize_binomial.py [S] [--mode upshift|left|center]
"""

from __future__ import annotations

import argparse
import math

from collatz_research import binomial_carry_trace, popcount


def visualize_binomial(s: int, mode: str = "upshift") -> None:
    original_grid = [[f"2^{i}"] * math.comb(s, i) for i in range(s + 1)]

    if mode == "upshift":
        max_count = max((len(row) for row in original_grid), default=0)
        columns: list[list[str]] = [[] for _ in range(max_count)]
        for row in original_grid:
            for c_idx, term in enumerate(row):
                columns[c_idx].append(term)
        display_grid: list[list[str]] = [[] for _ in range(s + 1)]
        for col in columns:
            for new_r, term in enumerate(col):
                display_grid[new_r].append(term)
    else:
        display_grid = original_grid

    display_strs = [" ".join(row) for row in display_grid]
    max_width = max((len(line) for line in display_strs), default=0)

    print("=" * 78)
    print(f"Binomial Expansion of 3^{s} = (2 + 1)^{s} = {3**s}  [{mode.upper()} MODE]")
    print(f"Total choice-tree leaves: 2^{s} = {1 << s}")
    print("=" * 78)
    for i, row in enumerate(display_grid):
        label = f"row {i:<2d} [x{len(row):<3d}] |"
        line = display_strs[i].center(max_width) if mode == "center" else display_strs[i].ljust(max_width)
        print(f"{label} {line}")

    rows = binomial_carry_trace(s)
    bits_msb = "".join(str(r["bit"]) for r in reversed(rows))
    print("-" * 78)
    print(f"Resolved binary 3^{s} = {bits_msb}  (popcount = {popcount(3**s)})")
    print("=" * 78)


def main() -> None:
    parser = argparse.ArgumentParser(description="Visualize (2+1)^S binomial expansion.")
    parser.add_argument("s", nargs="?", type=int, default=5, help="Exponent S (default: 5).")
    parser.add_argument(
        "--mode",
        choices=("upshift", "left", "center"),
        default="upshift",
        help="Layout mode for the Pascal term grid.",
    )
    args = parser.parse_args()
    visualize_binomial(args.s, args.mode)


if __name__ == "__main__":
    main()
