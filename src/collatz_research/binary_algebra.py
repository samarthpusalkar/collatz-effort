"""Parallel binary carry algebra for the Collatz 3x operation (Theorems 2.1 - 2.3)."""

from __future__ import annotations

from dataclasses import dataclass

from .core import decompose_blocks


@dataclass(frozen=True)
class Binary3xBreakdown:
    """Bitwise synthesis components of ``3 * x`` via isolated block expansions."""

    x: int
    block_expansions: tuple[int, ...]
    partial_sum: int
    first_order_carry: int
    carry_collision: int
    second_sum: int
    second_carry: int
    final_sum: int


def expand_isolated_block(start: int, length: int) -> int:
    """Compute ``3 * G(start, length)`` using the closed-form Theorem 2.1 bit pattern."""
    if start < 0 or length < 1:
        raise ValueError("start >= 0 and length >= 1 required.")
    if length == 1:
        return 0b11 << start
    # 10 + (length - 2) ones + 01
    middle_ones = ((1 << (length - 2)) - 1) << (start + 2)
    return (1 << (start + length + 1)) | middle_ones | (1 << start)


def synthesize_3x(x: int) -> Binary3xBreakdown:
    """Compute ``3 * x`` via Theorems 2.1 - 2.3 parallel Boolean carry decomposition."""
    if x <= 0:
        raise ValueError("x must be a positive integer.")

    decomp = decompose_blocks(x)
    expansions = tuple(expand_isolated_block(start, length) for start, length in decomp.blocks)

    partial_sum = 0
    for e in expansions:
        partial_sum ^= e

    # By Theorem 2.2, only adjacent expansions can overlap (when gap == 1 and right length >= 2).
    raw_overlap = 0
    for i in range(len(expansions) - 1):
        raw_overlap |= expansions[i] & expansions[i + 1]
    first_order_carry = raw_overlap << 1

    # By Theorem 2.3, collisions occur where first-order carry meets a singleton expansion.
    carry_collision = partial_sum & first_order_carry
    second_sum = (partial_sum | first_order_carry) ^ carry_collision
    second_carry = (first_order_carry & carry_collision) << 1
    final_sum = second_sum + second_carry

    return Binary3xBreakdown(
        x=x,
        block_expansions=expansions,
        partial_sum=partial_sum,
        first_order_carry=first_order_carry,
        carry_collision=carry_collision,
        second_sum=second_sum,
        second_carry=second_carry,
        final_sum=final_sum,
    )


def predict_first_order_carries(x: int) -> list[int]:
    """Predict bit positions of first-order carries directly from block/gap structure (Theorem 2.2).

    Returns sorted bit indices ``k_L + 1`` where carry = 1.
    """
    decomp = decompose_blocks(x)
    positions: list[int] = []
    for i in range(len(decomp.blocks) - 1):
        _, right_len = decomp.blocks[i]
        left_start, _ = decomp.blocks[i + 1]
        gap = decomp.gaps[i]
        if gap == 1 and right_len >= 2:
            positions.append(left_start + 1)
    return positions


def predict_carry_collisions(x: int) -> list[int]:
    """Predict bit positions of second-order carry collisions (Theorem 2.3)."""
    decomp = decompose_blocks(x)
    positions: list[int] = []
    for i in range(len(decomp.blocks) - 1):
        _, right_len = decomp.blocks[i]
        left_start, left_len = decomp.blocks[i + 1]
        gap = decomp.gaps[i]
        if gap == 1 and right_len >= 2 and left_len == 1:
            positions.append(left_start + 1)
    return positions
