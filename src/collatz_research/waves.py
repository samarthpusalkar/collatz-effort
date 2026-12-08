"""Base-agnostic binomial waves, 2-adic Diophantine encoding, and window density laws (Theorems 5.1 - 5.4)."""

from __future__ import annotations

import math
from dataclasses import dataclass

from .core import popcount, v2


@dataclass(frozen=True)
class DiophantineSolution:
    """Result of solving the 2-adic Diophantine recurrence for ``2^k - 1`` (Theorem 5.2)."""

    k: int
    M: int
    taus: tuple[int, ...]
    cumulative_evens_after_decay: int
    remaining_standard_steps: int
    total_standard_steps: int
    total_odd_steps: int


def binomial_carry_trace(s: int) -> list[dict[str, int]]:
    """Trace base-2 carry resolution of Pascal's row ``(2 + 1)^s = 3^s``."""
    if s < 0:
        raise ValueError("s must be non-negative.")
    rows: list[dict[str, int]] = []
    carry = 0
    j = 0
    while j <= s or carry > 0:
        coeff = math.comb(s, j) if j <= s else 0
        total = coeff + carry
        bit = total & 1
        carry_out = total >> 1
        rows.append(
            {
                "power": j,
                "binomial_coeff": coeff,
                "carry_in": carry,
                "total": total,
                "bit": bit,
                "carry_out": carry_out,
            }
        )
        carry = carry_out
        j += 1
    return rows


def initial_decay_valuation(k: int) -> int:
    """Closed-form ``tau_1 = v2(3^k - 1)`` via LTE (Theorem 5.1)."""
    if k < 1:
        raise ValueError("k must be >= 1.")
    if k % 2 == 1:
        return 1
    return v2(k) + 2


def solve_repunit_diophantine(k: int, max_m: int = 10_000) -> DiophantineSolution:
    """Solve the implicit 2-adic Diophantine recurrence for ``2^k - 1`` (Theorem 5.2)."""
    if k < 1:
        raise ValueError("k must be >= 1.")

    tau_1 = v2(3**k - 1)
    taus = [tau_1]
    c_list = [0, tau_1]
    c_m = tau_1
    m_cur = 1

    # Maintain running carry sum S_{m} = sum_{i=1}^{m-1} 3^{m-1-i} 2^{C_i} in O(1) per step.
    carry_sum = 0
    pow3_km1 = 3**k
    pow3_m1 = 1

    while m_cur <= max_m:
        lhs = (1 << c_m) - carry_sum
        rhs = pow3_km1 - pow3_m1
        if lhs == rhs:
            rem_steps = (m_cur - 1) + c_m
            total_steps = 2 * k + rem_steps
            total_odd = k + (m_cur - 1)
            return DiophantineSolution(
                k=k,
                M=m_cur,
                taus=tuple(taus),
                cumulative_evens_after_decay=c_m,
                remaining_standard_steps=rem_steps,
                total_standard_steps=total_steps,
                total_odd_steps=total_odd,
            )

        # Advance m -> m + 1: S_{m+1} = 3 * S_m + 2^{C_m}
        carry_sum = 3 * carry_sum + (1 << c_m)
        pow3_km1 *= 3
        pow3_m1 *= 3
        arg = pow3_km1 - pow3_m1 + carry_sum
        tau_next = v2(arg) - c_m
        taus.append(tau_next)
        c_m += tau_next
        c_list.append(c_m)
        m_cur += 1

    raise RuntimeError(f"Diophantine root M exceeded max_m={max_m} for k={k}.")


def isolated_window_period(window_bits: int) -> int:
    """Exact period ``P(l)`` of ``(-3^t) mod 2^l`` returning to all-ones (Theorem 5.3)."""
    if window_bits < 1:
        raise ValueError("window_bits must be >= 1.")
    if window_bits == 1:
        return 1
    if window_bits == 2:
        return 2
    return 1 << (window_bits - 2)


def isolated_window_state(k: int, l: int, t: int) -> int:
    """Compute ``((2^k - 1) * 3^t) mod 2^l`` in ``O(log t)`` time via modular exponentiation."""
    if k < 1 or l < 1 or t < 0:
        raise ValueError("k >= 1, l >= 1, and t >= 0 required.")
    mod = 1 << l
    term3 = pow(3, t, mod)
    if k >= l:
        return (-term3) % mod
    return (((1 << k) * term3) - term3) % mod


def isolated_window_expected_ones(l: int) -> float:
    """Exact period-averaged number of 1-bits in ``(-3^t) mod 2^l`` (Theorem 5.3)."""
    if l < 1:
        raise ValueError("l must be >= 1.")
    if l == 1:
        return 1.0
    if l == 2:
        return 1.5
    # Bits 0 and 2 are fixed at 1 (mod 8 invariant); bit 1 and bits 3..l-1 average 0.5.
    return (l + 2) / 2.0


def rk_countdown_wave_state(k: int, s: int) -> int:
    """Analytic trimmed countdown state ``C^(s)(2^k - 1) = 3^s * 2^{k-s} - 1`` (Theorem 5.4)."""
    if k < 1 or not (0 <= s <= k):
        raise ValueError("Requires k >= 1 and 0 <= s <= k.")
    return (3**s) * (1 << (k - s)) - 1


def periodic_carry_superposition(k: int, p: int, period: int, t: int) -> int:
    """Closed-form state of ``2^k - 1`` receiving carry ``2^p`` at steps ``m * period`` (Theorem 5.4)."""
    if k < 1 or p < 0 or period < 1 or t < 0:
        raise ValueError("Invalid parameters for periodic carry superposition.")
    n_hits = t // period
    base = (3**t) * ((1 << k) - 1)
    if n_hits == 0:
        return base
    rem = t % period
    geom_sum = (1 << p) * (3**rem) * ((3 ** (n_hits * period) - 1) // (3**period - 1))
    return base + geom_sum


def rk_breach_expected_ones(k: int, s: int, l: int) -> float:
    """Exact period-averaged ones in lowest ``l`` bits of ``3^s * 2^{k-s} - 1`` (Theorem 5.4)."""
    solid = k - s
    if l <= solid:
        return float(l)
    m = l - solid
    if m == 1:
        return float(solid)
    if m == 2:
        return solid + 0.5
    # Upper m bits equal (3^s - 1) mod 2^m: bits 0 and 2 are fixed at 0; others average 0.5.
    return solid + (m - 2) / 2.0
