"""2020 Lattice representation g(x, -y) = 2^x(y + 1) - 1 and 2-adic odd-part matrix.

Implements Theorems 1.1, 1.2, and 1.3 (docs/01-lattice-perspective.md) as well as
the companion bijective 2-adic matrix M(r, c) = (2r + 1) * 2^c.
"""

from __future__ import annotations

from dataclasses import dataclass

from .core import odd_part, v2


@dataclass(frozen=True)
class LatticePoint:
    """A point ``(x, -y)`` on the fourth-quadrant lattice ``g(x, -y) = 2^x(y + 1) - 1``."""

    x: int
    y: int

    @property
    def value(self) -> int:
        return lattice_value(self.x, self.y)

    @property
    def row_jump(self) -> int:
        """Downward row displacement ``Delta_y = 2(y + 1)`` under one shortened odd step."""
        return 2 * (self.y + 1)


def lattice_value(x: int, y: int) -> int:
    """Evaluate ``g(x, -y) = 2^x (y + 1) - 1``."""
    if x < 0 or y < 0:
        raise ValueError("Lattice indices x and y must be non-negative.")
    return (1 << x) * (y + 1) - 1


def lattice_coordinates(t: int) -> list[LatticePoint]:
    """Return all lattice coordinates ``(x, -y)`` with ``g(x, -y) = t`` (Theorem 1.1).

    Ordered from ``x = 0`` up to the canonical rightmost coordinate ``x = v2(t + 1)``.
    """
    if t < 0:
        raise ValueError("t must be a non-negative integer.")
    m = v2(t + 1)
    return [LatticePoint(x=x, y=((t + 1) >> x) - 1) for x in range(m + 1)]


def canonical_lattice_point(t: int) -> LatticePoint:
    """Return the canonical (rightmost) lattice point ``(v2(t+1), -y)`` of ``t``.

    At this coordinate ``x = rk(t)`` and ``y`` is always even.
    """
    if t < 0:
        raise ValueError("t must be a non-negative integer.")
    x = v2(t + 1)
    y = ((t + 1) >> x) - 1
    return LatticePoint(x=x, y=y)


def lattice_step(point: LatticePoint) -> LatticePoint:
    """Apply ``f(x, -y) = (x - 1, -(3y + 2))`` corresponding to ``(3t + 1)/2`` (Theorem 1.2)."""
    if point.x < 1:
        raise ValueError("Lattice step requires x >= 1 (odd lattice value).")
    return LatticePoint(x=point.x - 1, y=3 * point.y + 2)


def lattice_collapse_value(x: int, y: int) -> int:
    """Compute ``H(x, -y) = 3^x(y + 1) - 1`` reached after ``x`` shortened steps (Theorem 1.3)."""
    if x < 0 or y < 0:
        raise ValueError("x and y must be non-negative.")
    return (3**x) * (y + 1) - 1


def lattice_countdown_path(t: int) -> list[LatticePoint]:
    """Trace the diagonal countdown walk from ``canonical_lattice_point(t)`` to column ``x = 0``."""
    pt = canonical_lattice_point(t)
    path = [pt]
    while pt.x > 0:
        pt = lattice_step(pt)
        path.append(pt)
    return path


def odd_matrix_value(row: int, col: int) -> int:
    """Evaluate the bijective 2-adic odd-part matrix ``M(row, col) = (2*row + 1) * 2^col``."""
    if row < 0 or col < 0:
        raise ValueError("Matrix indices must be non-negative.")
    return (2 * row + 1) << col


def odd_matrix_coordinates(n: int) -> tuple[int, int]:
    """Return unique ``(row, col)`` such that ``M(row, col) = n`` for positive ``n``."""
    if n <= 0:
        raise ValueError("n must be a positive integer.")
    col = v2(n)
    odd = odd_part(n)
    row = (odd - 1) // 2
    return row, col
