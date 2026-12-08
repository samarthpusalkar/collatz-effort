"""Core Collatz arithmetic, 2-adic valuation, and binary block/gap primitives."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class BlockDecomposition:
    """Binary block-and-gap decomposition of a positive integer (LSB to MSB).

    Attributes:
        blocks: List of ``(start_bit, length)`` pairs ordered right-to-left (LSB first).
        gaps: List of zero-run lengths separating consecutive blocks (right-to-left).
    """

    blocks: tuple[tuple[int, int], ...]
    gaps: tuple[int, ...]

    @property
    def lengths(self) -> list[int]:
        """Block lengths ordered right-to-left (LSB to MSB)."""
        return [length for _, length in self.blocks]

    @property
    def rk(self) -> int:
        """Length of the rightmost block of ones (0 if the integer is even)."""
        if not self.blocks or self.blocks[0][0] != 0:
            return 0
        return self.blocks[0][1]

    @property
    def lk(self) -> int:
        """Length of the leftmost (most significant) block of ones."""
        return self.blocks[-1][1] if self.blocks else 0

    @property
    def block_values_ltr(self) -> list[int]:
        """Integer values of each isolated 1-block, ordered left-to-right (MSB to LSB)."""
        return [
            ((1 << length) - 1) << start
            for start, length in reversed(self.blocks)
        ]

    @property
    def boundaries(self) -> list[tuple[int, int]]:
        """Base-agnostic exponent boundaries ``(U_i, L_i)`` so ``x = sum(2^U_i - 2^L_i)``."""
        return [(start + length, start) for start, length in self.blocks]


def v2(n: int) -> int:
    """Return the 2-adic valuation (number of trailing zero bits) of a nonzero integer."""
    if n == 0:
        raise ValueError("2-adic valuation v2(0) is undefined (infinite).")
    n = abs(n)
    return (n & -n).bit_length() - 1


def lsb(n: int) -> int:
    """Return the value of the lowest set bit ``2^{v2(n)}`` for nonzero ``n``."""
    if n == 0:
        return 0
    return n & -n


def popcount(n: int) -> int:
    """Return the binary Hamming weight (number of 1-bits) of a non-negative integer."""
    if n < 0:
        raise ValueError("popcount expects a non-negative integer.")
    return n.bit_count()


def odd_part(n: int) -> int:
    """Strip all factors of 2 from positive integer ``n``."""
    if n <= 0:
        raise ValueError("odd_part expects a positive integer.")
    return n >> v2(n)


def is_repunit(n: int) -> bool:
    """Return True iff ``n = 2^k - 1`` for some ``k >= 1``."""
    return n > 0 and (n & (n + 1)) == 0


def decompose_blocks(n: int) -> BlockDecomposition:
    """Decompose a positive integer ``n`` into maximal 1-blocks and 0-gaps (LSB to MSB)."""
    if n <= 0:
        raise ValueError("decompose_blocks expects a positive integer.")
    bits_rev = bin(n)[2:][::-1]
    blocks: list[tuple[int, int]] = []
    i = 0
    length_bits = len(bits_rev)
    while i < length_bits:
        if bits_rev[i] == "1":
            start = i
            while i < length_bits and bits_rev[i] == "1":
                i += 1
            blocks.append((start, i - start))
        else:
            i += 1

    gaps: list[int] = []
    for idx in range(len(blocks) - 1):
        right_end = blocks[idx][0] + blocks[idx][1]
        left_start = blocks[idx + 1][0]
        gaps.append(left_start - right_end)

    return BlockDecomposition(blocks=tuple(blocks), gaps=tuple(gaps))


def right_k(n: int) -> int:
    """Return ``rk(n) = v2(n + 1)``, the count of trailing 1-bits of ``n``."""
    if n < 0:
        raise ValueError("right_k expects a non-negative integer.")
    return v2(n + 1)


def left_k(n: int) -> int:
    """Return ``lk(n)``, the length of the leftmost contiguous run of 1-bits."""
    if n <= 0:
        raise ValueError("left_k expects a positive integer.")
    return decompose_blocks(n).lk


def count_isolated_singletons(n: int) -> int:
    """Count maximal blocks of length exactly 1 in the binary representation of ``n``."""
    if n <= 0:
        raise ValueError("count_isolated_singletons expects a positive integer.")
    return sum(1 for _, length in decompose_blocks(n).blocks if length == 1)


def collatz_standard_step(n: int) -> int:
    """Perform one standard Collatz step: ``n/2`` if even, ``3n+1`` if odd."""
    if n <= 0:
        raise ValueError("Collatz step expects a positive integer.")
    return n // 2 if n % 2 == 0 else 3 * n + 1


def collatz_odd_step(x: int) -> tuple[int, int]:
    """Perform one accelerated odd-to-odd Collatz step ``C(x) = (3x+1) / 2^v``.

    Returns:
        ``(next_odd, v)`` where ``v = v2(3x + 1)``.
    """
    if x <= 0 or x % 2 == 0:
        raise ValueError("collatz_odd_step expects a positive odd integer.")
    y = 3 * x + 1
    tz = v2(y)
    return y >> tz, tz


def collatz_standard_orbit(n: int, max_steps: int = 100_000) -> list[int]:
    """Return the full standard Collatz orbit from ``n`` until reaching ``1``."""
    if n <= 0:
        raise ValueError("Start value must be a positive integer.")
    orbit = [n]
    cur = n
    for _ in range(max_steps):
        if cur == 1:
            break
        cur = collatz_standard_step(cur)
        orbit.append(cur)
    return orbit


def collatz_odd_orbit(n: int, max_steps: int = 100_000) -> list[tuple[int, int]]:
    """Return the accelerated odd-to-odd trajectory starting from ``odd_part(n)``.

    Returns:
        List of ``(odd_value, tz_to_next)`` tuples; the final entry at ``1`` has ``tz = 0``.
    """
    cur = odd_part(n)
    orbit: list[tuple[int, int]] = []
    for _ in range(max_steps):
        if cur == 1:
            orbit.append((1, 0))
            break
        nxt, tz = collatz_odd_step(cur)
        orbit.append((cur, tz))
        cur = nxt
    return orbit


def unshifted_collatz(x: int, steps: int) -> int:
    """Compute ``U_steps`` under ``U_{n+1} = 3 U_n + LSB(U_n)`` (Theorem 4.1)."""
    if x <= 0:
        raise ValueError("x must be positive.")
    u = x
    for _ in range(steps):
        u = 3 * u + lsb(u)
    return u


def repunit_preimages(k: int, max_v: int = 40) -> list[tuple[int, int]]:
    """Return odd preimages ``(v, x)`` with ``C(x) = 2^k - 1`` up to ``v <= max_v`` (Theorem 3.7)."""
    if k < 1:
        raise ValueError("k must be >= 1.")
    if k % 2 == 0:
        return []
    target = (1 << k) - 1
    results: list[tuple[int, int]] = []
    start_v = 4 if k == 1 else 2
    for v in range(start_v, max_v + 1, 2):
        num = target * (1 << v) - 1
        assert num % 3 == 0
        results.append((v, num // 3))
    return results
