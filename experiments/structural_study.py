"""Consolidated exploratory study script reproducing empirical observations in docs/03 and docs/04.

Usage:
    PYTHONPATH=src python3 experiments/structural_study.py [all|overshoot|attractors|bigdiv|lk|omega3]
"""

from __future__ import annotations

import argparse
from collections import Counter
import random

from collatz_research import (
    collatz_odd_orbit,
    collatz_odd_step,
    decompose_blocks,
    popcount,
)


def study_overshoot() -> None:
    print("=" * 78)
    print("STUDY 1: Bit-Length Overshoot Bounds (Observation 1, docs/03)")
    print("=" * 78)
    rng = random.Random(42)
    cases: list[tuple[int, str]] = []
    for k in (20, 30, 40, 50, 60):
        cases.append(((1 << k) - 1, f"repunit 2^{k}-1"))
        cases.append(((1 << k) + 1, f"sparse 2^{k}+1"))
    for n_singles in (15, 25):
        cases.append((int("10" * (n_singles - 1) + "1", 2), f"alternating ({n_singles} ones)"))
    for _ in range(5):
        bits = rng.randint(40, 60)
        val = rng.getrandbits(bits) | 1 | (1 << (bits - 1))
        cases.append((val, f"random {bits}-bit"))

    print(f"{'case':<24} {'start':>6} {'max':>6} {'overshoot':>10} {'ratio':>8} {'odd_steps':>10}")
    print("-" * 78)
    for x, label in cases:
        orbit = collatz_odd_orbit(x)
        start_len = x.bit_length()
        max_len = max(val.bit_length() for val, _ in orbit)
        print(
            f"{label:<24} {start_len:6d} {max_len:6d} {max_len - start_len:+10d} "
            f"{max_len / start_len:8.3f} {len(orbit) - 1:10d}"
        )


def study_attractors(limit: int = 1000) -> None:
    print("\n" + "=" * 78)
    print(f"STUDY 2: Most-Visited Odd Attractors Across Odd n in [3, {limit - 1}]")
    print("=" * 78)
    visits: Counter[int] = Counter()
    total_tested = 0
    for n in range(3, limit, 2):
        total_tested += 1
        for val, _ in collatz_odd_orbit(n):
            if val != n and val != 1:
                visits[val] += 1

    print(f"Total odd starts tested: {total_tested}")
    print(f"{'value':>8} {'binary':>18} {'visits':>8} {'share':>8}")
    print("-" * 48)
    for val, cnt in visits.most_common(12):
        print(f"{val:8d} {bin(val)[2:]:>18} {cnt:8d} {100.0 * cnt / total_tested:7.1f}%")


def study_big_divisions(limit: int = 2000) -> None:
    print("\n" + "=" * 78)
    print(f"STUDY 3: Largest Division Events (v2 >= 4) Encountered From Odd n < {limit}")
    print("=" * 78)
    seen: dict[int, int] = {}
    for n in range(3, limit, 2):
        for val, tz in collatz_odd_orbit(n):
            if tz >= 4 and val not in seen:
                seen[val] = tz

    top = sorted(seen.items(), key=lambda item: (-item[1], item[0]))[:15]
    print(f"{'x':>10} {'tz':>4} {'binary':>24} {'blocks (R->L)':>22}")
    print("-" * 68)
    for val, tz in top:
        decomp = decompose_blocks(val)
        print(f"{val:10d} {tz:4d} {bin(val)[2:]:>24} {str(decomp.lengths):>22}")


def study_lk_carry_pruning(k: int = 5, steps: int = 20) -> None:
    print("\n" + "=" * 78)
    print(f"STUDY 4: Isolated lk Growth vs Periodic Carry Pruning (k={k}, steps={steps})")
    print("=" * 78)

    def evolve(carry_every: int | None) -> list[int]:
        t_val = (1 << k) - 1
        group_counts = []
        for s in range(steps):
            group_counts.append(len(decompose_blocks(t_val).blocks))
            carry = 1 if (carry_every is not None and s % carry_every == 0) else 0
            t_val = 3 * t_val + carry
        return group_counts

    print(f"  Pure 3T (no carry)    groups: {evolve(None)}")
    print(f"  Periodic carry (/5)   groups: {evolve(5)}")
    print(f"  Periodic carry (/3)   groups: {evolve(3)}")
    print(f"  Every-step carry (rk) groups: {evolve(1)}")


def study_omega_3s(limit: int = 200) -> None:
    print("\n" + "=" * 78)
    print(f"STUDY 5: Hamming Weight Density of 3^s (OEIS A011754) for s = 1..{limit - 1}")
    print("=" * 78)
    densities = [popcount(3**s) / (3**s).bit_length() for s in range(1, limit)]
    mean_d = sum(densities) / len(densities)
    print(f"  Mean density : {mean_d:.6f}  (conjectured asymptotic limit: 0.500000)")
    print(f"  Min density  : {min(densities):.6f}")
    print(f"  Max density  : {max(densities):.6f}")
    print("\n  First 12 terms (s, omega(3^s), bit_length, density):")
    for s in range(12):
        val = 3**s
        w = popcount(val)
        bl = val.bit_length()
        print(f"    s={s:2d}: omega={w:2d}, bits={bl:2d}, density={w / bl:.4f}, bin={bin(val)[2:]}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Collatz empirical structural studies.")
    parser.add_argument(
        "study",
        nargs="?",
        default="all",
        choices=("all", "overshoot", "attractors", "bigdiv", "lk", "omega3"),
    )
    args = parser.parse_args()

    if args.study in ("all", "overshoot"):
        study_overshoot()
    if args.study in ("all", "attractors"):
        study_attractors()
    if args.study in ("all", "bigdiv"):
        study_big_divisions()
    if args.study in ("all", "lk"):
        study_lk_carry_pruning()
    if args.study in ("all", "omega3"):
        study_omega_3s()


if __name__ == "__main__":
    main()
