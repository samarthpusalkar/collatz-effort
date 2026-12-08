"""Lattice Phase Map ergodicity, Tao 3-adic duality, Dual Lattice cycles, and 2-adic stabilization.

Zero-dependency Python >=3.10 implementation of Theorems 6.1 through 8.3
(docs/06 through docs/08), matching the Lean 4 formalizations in lean/CollatzResearch/.
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from fractions import Fraction
import math

from .core import odd_part, popcount, right_k, v2


def v3(n: int) -> int:
    """Return the 3-adic valuation (highest power of 3 dividing nonzero ``n``)."""
    if n == 0:
        raise ValueError("3-adic valuation v3(0) is undefined (infinite).")
    n = abs(n)
    count = 0
    while n % 3 == 0:
        n //= 3
        count += 1
    return count


def collatz_short_step(n: int) -> int:
    """Shortened (Terras) Collatz step: ``n / 2`` if even, ``(3n + 1) / 2`` if odd."""
    if n < 0:
        raise ValueError("collatz_short_step expects a non-negative integer.")
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def parity_vector(n: int, steps: int) -> int:
    """Return the ``steps``-bit parity vector ``Phi_N(n) = sum_{j=0}^{N-1} (T^j(n) mod 2) * 2^j``."""
    if n < 0 or steps < 0:
        raise ValueError("n >= 0 and steps >= 0 required.")
    vec = 0
    cur = n
    for j in range(steps):
        if cur & 1:
            vec |= 1 << j
        cur = collatz_short_step(cur)
    return vec


@dataclass(frozen=True)
class LatticePhaseStep:
    """One full lattice phase jump ``t -> P(t) = (3^x(y + 1) - 1) / 2^l`` (Theorem 6.1)."""

    start_odd: int
    x: int
    y: int
    collapse_peak: int
    halvings: int
    next_odd: int


def lattice_phase_step(t: int) -> LatticePhaseStep:
    """Execute one Lattice Phase jump ``P(t)`` from a positive odd integer ``t``."""
    if t <= 0 or t % 2 == 0:
        raise ValueError("lattice_phase_step expects a positive odd integer.")
    x = right_k(t)
    y = ((t + 1) >> x) - 1
    peak = (3**x) * (y + 1) - 1
    halvings = v2(peak)
    nxt = peak >> halvings
    return LatticePhaseStep(
        start_odd=t,
        x=x,
        y=y,
        collapse_peak=peak,
        halvings=halvings,
        next_odd=nxt,
    )


def lattice_phase_orbit(n: int, max_phases: int = 100_000) -> list[LatticePhaseStep]:
    """Trace the Lattice Phase orbit from ``odd_part(n)`` until reaching ``1``."""
    cur = odd_part(n)
    steps: list[LatticePhaseStep] = []
    for _ in range(max_phases):
        if cur == 1:
            break
        rec = lattice_phase_step(cur)
        steps.append(rec)
        cur = rec.next_odd
    return steps


def lattice_phase_mgf(lam: float) -> float:
    """Exact Lattice Phase MGF ``M(lam) = 3^lam / ((2^(1+lam) - 3^lam) * (2^(1+lam) - 1))``."""
    if lam < 0.0:
        raise ValueError("lam must be non-negative.")
    p2 = 2.0 ** (1.0 + lam)
    p3 = 3.0**lam
    if p3 >= p2:
        raise ValueError("lam must satisfy 3^lam < 2^(1+lam) (lam < 1 / log2(3/2)).")
    return p3 / ((p2 - p3) * (p2 - 1.0))


def bad_parity_count(n_bits: int, threshold_exp: int) -> int:
    """Exact count of ``v in [0, 2^n_bits)`` with ``3^popcount(v) >= 2^threshold_exp``."""
    if n_bits < 0 or threshold_exp < 0:
        raise ValueError("n_bits >= 0 and threshold_exp >= 0 required.")
    total = 0
    rhs = 1 << threshold_exp
    for k in range(n_bits + 1):
        if 3**k >= rhs:
            total += math.comb(n_bits, k)
    return total


def _units_mod_3r(r: int) -> list[int]:
    if r < 1:
        raise ValueError("r >= 1 required.")
    mod = 3**r
    return [a for a in range(mod) if a % 3 != 0]


def syracuse_stationary_mod3r(r: int) -> dict[int, Fraction]:
    """Compute the EXACT rational stationary distribution of Tao's Syracuse chain on ``(Z/3^r Z)*``.

    Because ``a -> 2^{-v}(3a + 1)`` obliterates the initial state modulo ``3^r`` in exactly
    ``r`` steps (rank-1 plus nilpotent of index ``r``), ``r`` matrix-vector steps from any
    distribution yield the exact stationary rational distribution.
    """
    mod = 3**r
    units = _units_mod_3r(r)
    n = len(units)
    inv2 = pow(2, -1, mod)
    denom = Fraction(1) - Fraction(1, 1 << n)
    weights = [Fraction(1, 1 << j) / denom for j in range(1, n + 1)]

    # Start from uniform distribution and apply r exact transition steps (exact convergence!)
    dist: dict[int, Fraction] = {a: Fraction(1, n) for a in units}
    for _ in range(r):
        nxt: dict[int, Fraction] = {a: Fraction(0) for a in units}
        for a, prob in dist.items():
            cur = (3 * a + 1) % mod
            for w in weights:
                cur = (cur * inv2) % mod
                nxt[cur] += prob * w
        dist = nxt
    return dist


def lattice_phase_stationary_mod3r(r: int) -> dict[int, Fraction]:
    """Compute the EXACT rational stationary distribution of the Lattice Phase chain on ``(Z/3^r Z)*``.

    By Theorem 6.6 (Operator-Algebra Half-Shift Duality), ``pi_LatP(a) == pi_Syr(2a mod 3^r)``
    identically for every ``r >= 1`` and every ``a in (Z/3^r Z)*``.
    """
    mod = 3**r
    units = _units_mod_3r(r)
    n = len(units)
    inv2 = pow(2, -1, mod)
    denom = Fraction(1) - Fraction(1, 1 << n)

    l_powers: list[tuple[int, Fraction]] = []
    p = 1
    for j in range(1, n + 1):
        p = (p * inv2) % mod
        l_powers.append((p, Fraction(1, 1 << j) / denom))

    dist: dict[int, Fraction] = {a: Fraction(1, n) for a in units}
    for _ in range(r):
        nxt: dict[int, Fraction] = {a: Fraction(0) for a in units}
        for t, prob in dist.items():
            for x in range(1, r):
                wx = Fraction(1, 1 << x)
                u = ((t + 1) * pow(inv2, x, mod)) % mod
                h = ((3**x) * u - 1) % mod
                for p_inv2, wl in l_powers:
                    nxt[(h * p_inv2) % mod] += prob * wx * wl
            # Tail x >= r: 3^x == 0 (mod 3^r), so h == -1 (mod 3^r)
            wx_tail = Fraction(1, 1 << (r - 1))
            h_tail = mod - 1
            for p_inv2, wl in l_powers:
                nxt[(h_tail * p_inv2) % mod] += prob * wx_tail * wl
        dist = nxt
    return dist


def max_primitive_fourier_coeff(dist: dict[int, Fraction], r: int) -> float:
    """Compute ``max_{3 not dividing xi} |E[exp(2*pi*i * xi * X / 3^r)]|``."""
    mod = 3**r
    items = [(a, float(prob)) for a, prob in dist.items()]
    best = 0.0
    for xi in range(1, mod):
        if xi % 3 == 0:
            continue
        acc = 0j
        for a, p in items:
            acc += p * cmath.exp(2j * math.pi * (xi * a % mod) / mod)
        mag = abs(acc)
        if mag > best:
            best = mag
    return best


@dataclass(frozen=True)
class DualCycleSolution:
    """Exact rational solution of the Dual Lattice ``m``-Cycle Equation (Theorem 7.1)."""

    phases: tuple[tuple[int, int], ...]
    K: int
    L: int
    denominator: int
    dual_rhs: int
    y0_plus_1: Fraction
    t0: Fraction
    is_integer_cycle: bool


def evaluate_dual_lattice_cycle(phases: list[tuple[int, int]]) -> DualCycleSolution:
    """Evaluate the Dual Lattice ``m``-Cycle Equation for phase signature ``[(k_i, l_i), ...]``."""
    if not phases:
        raise ValueError("phases must be non-empty.")
    for k, l in phases:
        if k < 1 or l < 1:
            raise ValueError("All phase parameters k_i, l_i must be >= 1.")

    K = sum(k for k, _ in phases)
    L = sum(l for _, l in phases)
    k0 = phases[0][0]

    k_pref = [0]
    s_pref = [0]
    for k, l in phases:
        k_pref.append(k_pref[-1] + k)
        s_pref.append(s_pref[-1] + k + l)

    rhs = 0
    for i, (ki, li) in enumerate(phases):
        rhs += (3 ** (K - k_pref[i + 1])) * (1 << (s_pref[i] + ki - k0)) * ((1 << li) - 1)

    denom = (1 << (K + L)) - (3**K)
    y0_p1 = Fraction(rhs, denom)
    t0 = (1 << k0) * y0_p1 - 1
    return DualCycleSolution(
        phases=tuple(phases),
        K=K,
        L=L,
        denominator=denom,
        dual_rhs=rhs,
        y0_plus_1=y0_p1,
        t0=t0,
        is_integer_cycle=(t0.denominator == 1),
    )


def verify_convergent_1cycle_certificate() -> dict[str, object]:
    """Verify the pure-integer convergent-determinant certificate eliminating 1-cycles for ``2 <= k <= 15600``."""
    p9, q9 = 24727, 15601
    p10, q10 = 50508, 31867
    det = p9 * q10 - p10 * q9
    upper_ok = (3**q9) < (1 << p9)
    lower_ok = (1 << p10) < (3**q10)
    bernoulli_ok = 2 * (q9 * q10) < (1 << 30)

    # Exhaustive check for 2 <= k <= 29
    small_ok = True
    for k in range(2, 30):
        s = (3**k).bit_length()  # unique s with 2^(s-1) <= 3^k < 2^s
        l = s - k
        if (1 << s) - (3**k) < (1 << l):
            small_ok = False
            break

    return {
        "p9": p9,
        "q9": q9,
        "p10": p10,
        "q10": q10,
        "determinant": det,
        "upper_convergent_ok": upper_ok,
        "lower_convergent_ok": lower_ok,
        "bernoulli_k30_ok": bernoulli_ok,
        "small_2_to_29_ok": small_ok,
        "all_1cycles_excluded_up_to": 15600 if (det == 1 and upper_ok and lower_ok and bernoulli_ok and small_ok) else 0,
    }


def post_decay_odd(a: int, u: int = 1) -> int:
    """Exact post-decay odd state ``X_a(u) = (3^(2^a * u) - 1) / 2^(a + 2)`` (Theorem 8.1)."""
    if a < 1 or u < 1 or u % 2 == 0:
        raise ValueError("Requires a >= 1 and positive odd u.")
    num = (3 ** ((1 << a) * u)) - 1
    assert num % (1 << (a + 2)) == 0
    return num >> (a + 2)


def two_adic_quarter_log3(precision_bits: int, u: int = 1) -> int:
    """Compute ``(u / 4) * log_2(3) mod 2^precision_bits`` in ``O(precision_bits)`` via Theorem 8.1.

    Uses the exact quadratic recurrence ``X_{a+1} = X_a + 2^(a+1) * X_a^2 (mod 2^precision_bits)``!
    """
    if precision_bits < 1 or u < 1 or u % 2 == 0:
        raise ValueError("Requires precision_bits >= 1 and positive odd u.")
    mod = 1 << precision_bits
    # Base a = 1: X_1(u) = (9^u - 1) / 8 mod 2^precision_bits
    x = ((pow(9, u, mod << 3) - 1) >> 3) % mod
    a = 1
    while a + 1 < precision_bits:
        x = (x + ((1 << (a + 1)) * x * x)) % mod
        a += 1
    return x


def two_adic_post_decay_v2_sequence(u: int = 1, precision_bits: int = 64) -> list[int]:
    """Compute the universal 2-adic post-decay ``v2`` sequence of ``(u / 4) * log_2(3)`` (Theorem 8.1)."""
    cur = two_adic_quarter_log3(precision_bits, u=u)
    bits_valid = precision_bits
    seq: list[int] = []
    while bits_valid > 2:
        y = 3 * cur + 1
        tz = v2(y)
        if tz >= bits_valid:
            break
        seq.append(tz)
        bits_valid -= tz
        cur = (y >> tz) & ((1 << bits_valid) - 1)
    return seq


def dual_residual_trace(x: int, p: int, q: int, steps: int) -> list[tuple[int, int, int, Fraction]]:
    """Trace ``(N, T^N(x), res_N, Delta_N)`` under the exact dual ``3*Delta - 1`` law (Theorem 8.3)."""
    if x < 1 or q < 1 or steps < 0:
        raise ValueError("Requires x >= 1, q >= 1, steps >= 0.")
    cur = x
    k_cnt = 0
    out: list[tuple[int, int, int, Fraction]] = []
    for n in range(steps + 1):
        res = p * (3**k_cnt) - q * (1 << n) * cur
        delta = Fraction(res, q * (1 << n))
        out.append((n, cur, res, delta))
        if cur & 1:
            k_cnt += 1
        cur = collatz_short_step(cur)
    return out
