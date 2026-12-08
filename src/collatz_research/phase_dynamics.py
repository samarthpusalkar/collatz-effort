"""Lattice Phase Map ergodicity, Tao 3-adic duality, Dual Lattice cycles, 2-adic stabilization,
higher m-cycle bounds, 3-adic Doeblin spectral gaps, and arbitrary-m cycle obstructions.

Zero-dependency Python >=3.10 implementation of Theorems 6.1 through 16.3
(docs/06 through docs/16), matching the Lean 4 formalizations in lean/CollatzResearch/.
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


def height_exponent(m: int, p: int = 41, q: int = 65) -> tuple[int, int]:
    """Exact pure-integer height exponent ``(p^(m-1), D_m(p, q))`` for Theorem 9.1.

    Every positive ``m``-cycle satisfies ``2^(p^(m-1) * K) <= (t_min + 1)^(D_m(p, q))``
    whenever ``3^p <= 2^q``.
    """
    if m < 1 or p < 1 or q < p:
        raise ValueError("Requires m >= 1 and 1 <= p <= q.")
    num = p ** (m - 1)
    den = sum((q**j) * (p ** (m - 1 - j)) for j in range(m))
    return num, den


def verify_m1_to_6_global_certificate() -> dict[str, object]:
    """Verify the pure-integer stopping-time + 3-zone cascading convergent certificate (Theorems 9.3–9.4).

    Unconditionally excludes all non-trivial Collatz ``m``-cycles for ``1 <= m <= 6`` up to
    ``K <= 301,738``, past the Laurent–Mignotte–Nesterenko (1995) Corollary 2 crossover.
    """
    # 1. Stopping time <= 81 for all 2 <= n <= 6000
    max_stop = 0
    for n in range(2, 6001):
        cur = n
        for step in range(1, 200):
            cur = collatz_short_step(cur)
            if cur < n:
                if step > max_stop:
                    max_stop = step
                break
        else:
            raise AssertionError(f"Stopping time exceeded 200 for n={n}")

    # 2. Zone 0: 1 <= K <= 340 excluded by t_min >= 6000 for all m <= 6
    zone0_ok = True
    for K in range(1, 341):
        p3 = 3**K
        s = p3.bit_length()
        if (1 << s) <= p3:
            s += 1
        if p3 * (6001**6) > (1 << s) * (6000**6):
            zone0_ok = False
            break

    # 3. Three cascading convergent margin certificates (all det == 1)
    z1_ok = (
        (1 << 1054) < (3**665)
        and ((1 << 10) + 1) * (3**306) < (1 << 10) * (1 << 485)
        and (485 * 665 - 1054 * 306 == 1)
    )
    z2_ok = (
        (1 << 50508) < (3**31867)
        and ((1 << 16) + 1) * (3**15601) < (1 << 16) * (1 << 24727)
        and (24727 * 31867 - 50508 * 15601 == 1)
    )
    z3_ok = (
        (1 << 176251) < (3**111202)
        and ((1 << 24) + 1) * (3**190537) < (1 << 24) * (1 << 301994)
        and (301994 * 111202 - 176251 * 190537 == 1)
    )

    num6, den6 = height_exponent(6, 41, 65)
    lmn_at_301739 = (107 * 21 * 21) // 4
    lmn_crossover_ok = den6 * (lmn_at_301739 + 4) <= num6 * 301739

    all_ok = (max_stop <= 81) and zone0_ok and z1_ok and z2_ok and z3_ok and lmn_crossover_ok
    return {
        "max_stopping_time_2_to_6000": max_stop,
        "zone0_K_1_to_340_ok": zone0_ok,
        "zone1_p7_q7_ok": z1_ok,
        "zone2_p9_q9_ok": z2_ok,
        "zone3_p13_q13_ok": z3_ok,
        "lmn_crossover_m6_ok": lmn_crossover_ok,
        "unconditional_K_excluded_up_to": 301738 if all_ok else 0,
        "global_m_excluded": (1, 2, 3, 4, 5, 6) if all_ok else (),
    }


def doeblin_contraction_mod3r(r: int) -> dict[str, object]:
    """Compute exact Doeblin minorization weight, Dobrushin coefficient, and Eisenstein 3-fiber
    contraction factor of ``T_LatP`` on ``(Z / 3^r Z)*`` (Theorems 10.1–10.3).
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

    # Build exact transition columns col[t][b] = P(t -> b)
    cols: dict[int, dict[int, Fraction]] = {}
    for t in units:
        col: dict[int, Fraction] = {b: Fraction(0) for b in units}
        for x in range(1, r):
            wx = Fraction(1, 1 << x)
            u = ((t + 1) * pow(inv2, x, mod)) % mod
            h = ((3**x) * u - 1) % mod
            for p_inv2, wl in l_powers:
                col[(h * p_inv2) % mod] += wx * wl
        wx_tail = Fraction(1, 1 << (r - 1))
        h_tail = mod - 1
        for p_inv2, wl in l_powers:
            col[(h_tail * p_inv2) % mod] += wx_tail * wl
        cols[t] = col

    # Exact Doeblin minorization nu_min(b) = min_t P(t -> b)
    nu_min = {b: min(cols[t][b] for t in units) for b in units}
    exact_eps = sum(nu_min.values())
    theoretical_eps = Fraction(1, 1 << (r - 1))

    # Exact Dobrushin coefficient delta(T) = (1/2) max_{t1, t2} ||P(t1,.) - P(t2,.)||_1
    dobrushin = Fraction(0)
    for i, t1 in enumerate(units):
        for t2 in units[i + 1 :]:
            tv = Fraction(1, 2) * sum(abs(cols[t1][b] - cols[t2][b]) for b in units)
            if tv > dobrushin:
                dobrushin = tv

    # Eisenstein 3-fiber contraction factor for r >= 2
    if r == 1:
        eisenstein_ratio = 1.0 / math.sqrt(3.0)
    else:
        X = 1 << (2 * (3 ** (r - 2)))
        eisenstein_ratio = (X - 1) / math.sqrt(X * X + X + 1)

    return {
        "r": r,
        "modulus": mod,
        "units": n,
        "theoretical_doeblin_eps": theoretical_eps,
        "exact_doeblin_eps": exact_eps,
        "doeblin_minorization_holds": exact_eps >= theoretical_eps,
        "exact_dobrushin_coeff": dobrushin,
        "tv_bound_holds": dobrushin <= Fraction(1) - theoretical_eps,
        "eisenstein_fiber_factor": eisenstein_ratio,
    }


def post_decay_mod_pow2(bits: int, a: int, u: int = 1) -> int:
    """Compute ``X_a(u) mod 2^bits`` in ``O(a)`` modular squarings via Theorem 8.1(a) / Theorem 11.3(a)."""
    if bits < 1 or a < 1 or u < 1 or u % 2 == 0:
        raise ValueError("Requires bits >= 1, a >= 1, positive odd u.")
    mod = 1 << bits
    x = ((pow(9, u, mod << 3) - 1) >> 3) % mod
    for k in range(1, a):
        x = (x + ((1 << (k + 1)) * x * x)) % mod
    return x


def mersenne_power_post_peak_collapse(n_steps: int, u: int = 1) -> dict[str, object]:
    """Compute the exact universal post-peak collapse guarantee for all ``a >= n_steps - 1`` (Theorem 11.3)."""
    if n_steps < 2:
        raise ValueError("Requires n_steps >= 2.")
    x0 = post_decay_mod_pow2(n_steps, n_steps - 1, u=u)
    pv = parity_vector(x0, n_steps)
    odd_cnt = popcount(pv)
    ratio = Fraction(3**odd_cnt, 1 << n_steps)
    return {
        "u": u,
        "n_steps": n_steps,
        "valid_for_all_a_ge": n_steps - 1,
        "x_mod_2n": x0,
        "odd_steps": odd_cnt,
        "multiplier_fraction": ratio,
        "collapse_factor": float(Fraction(1) / ratio),
    }


def verify_arbitrary_m_cycle_bounds() -> dict[str, object]:
    """Verify the Crandall/Eliahou arbitrary-``m`` universal cycle length bounds (Theorem 12.1)."""
    uncond_ok = (
        (1 << 84) < (3**53)
        and (87 + 1) * (3**41) < 87 * (1 << 65)
        and (65 * 53 - 84 * 41 == 1)
        and (41 * (87 + 93) <= 3 * 6001)
        and (1 << 148) < (3**94)
    )
    barina_ok = (
        (1 << 176251) < (3**111202)
        and ((1 << 24) + 1) * (3**190537) < (1 << 24) * (1 << 301994)
        and (301994 * 111202 - 176251 * 190537 == 1)
        and (190537 * ((1 << 24) + 301738) <= 3 * 1_085_000_000_000)
        and (1 << 478244) < (3**301739)
    )
    return {
        "unconditional_ok": uncond_ok,
        "unconditional_min_K": 94 if uncond_ok else 0,
        "unconditional_min_S": 149 if uncond_ok else 0,
        "unconditional_min_standard_steps": 243 if uncond_ok else 0,
        "barina_floor_ok": barina_ok,
        "barina_min_K": 301739 if barina_ok else 0,
        "barina_min_S": 478245 if barina_ok else 0,
        "barina_min_standard_steps": 779984 if barina_ok else 0,
    }


def sign_and_constant_sensitivity_cycles() -> dict[str, list[list[int]]]:
    """Trace the explicit positive cycles of ``3n - 1`` and ``3n + 5`` (Theorem 12.2(b))."""

    def _trace(start: int, c: int) -> list[int]:
        orbit = [start]
        cur = start
        while True:
            cur = cur // 2 if cur % 2 == 0 else (3 * cur + c) // 2
            if cur == start:
                return orbit
            orbit.append(cur)

    return {
        "3n-1": [_trace(1, -1), _trace(5, -1), _trace(17, -1)],
        "3n+5": [_trace(1, 5), _trace(5, 5), _trace(19, 5), _trace(23, 5)],
    }


def certified_pow_upper_trace(
    base: int, exp: int, precision: int = 192
) -> tuple[list[tuple[bool, int, int]], int, int]:
    """Generate and self-verify a proof-carrying binary-exponentiation upper trace (Theorem 13.1).

    Guarantees ``2^precision * base^exp <= m_final * 2^e_final`` with every step checked in pure int.
    """
    mask = 1 << precision
    bits = [bool((exp >> i) & 1) for i in range(exp.bit_length() - 1, -1, -1)]
    cur_q, cur_m, cur_e = 0, mask, 0
    trace: list[tuple[bool, int, int]] = []
    for bit in bits:
        q_next = 2 * cur_q + (1 if bit else 0)
        val = (base * cur_m * cur_m) if bit else (cur_m * cur_m)
        sh = max(0, val.bit_length() - precision)
        if 2 * cur_e + sh < precision:
            sh = precision - 2 * cur_e
        m_next = (val + (1 << sh) - 1) >> sh
        if m_next >= mask:
            sh += 1
            m_next = (val + (1 << sh) - 1) >> sh
        e_next = 2 * cur_e + sh - precision
        assert 2 * cur_e <= precision + e_next
        assert val <= m_next * (1 << (precision + e_next - 2 * cur_e))
        trace.append((bit, m_next, e_next))
        cur_q, cur_m, cur_e = q_next, m_next, e_next
    assert cur_q == exp
    return trace, cur_m, cur_e


def certified_pow_lower_trace(
    base: int, exp: int, precision: int = 192
) -> tuple[list[tuple[bool, int, int]], int, int]:
    """Generate and self-verify a proof-carrying binary-exponentiation lower trace (Theorem 13.1).

    Guarantees ``m_final * 2^e_final <= 2^precision * base^exp`` with every step checked in pure int.
    """
    mask = 1 << precision
    bits = [bool((exp >> i) & 1) for i in range(exp.bit_length() - 1, -1, -1)]
    cur_q, cur_m, cur_e = 0, mask, 0
    trace: list[tuple[bool, int, int]] = []
    for bit in bits:
        q_next = 2 * cur_q + (1 if bit else 0)
        val = (base * cur_m * cur_m) if bit else (cur_m * cur_m)
        sh = max(0, val.bit_length() - precision)
        if 2 * cur_e + sh < precision:
            sh = precision - 2 * cur_e
        m_next = val >> sh
        e_next = 2 * cur_e + sh - precision
        assert 2 * cur_e <= precision + e_next
        assert m_next * (1 << (precision + e_next - 2 * cur_e)) <= val
        trace.append((bit, m_next, e_next))
        cur_q, cur_m, cur_e = q_next, m_next, e_next
    assert cur_q == exp
    return trace, cur_m, cur_e


def verify_record_cycle_certificates() -> dict[str, object]:
    """Verify Hercher's 186.26B-step record and global m<=77 (2^68) / m<=82 (2^71) certificates (Doc 13)."""
    p_prec = 192

    def _check_lo(p_exp: int, q_exp: int) -> bool:
        _, m_f, e_f = certified_pow_lower_trace(3, q_exp, p_prec)
        return e_f <= p_exp + p_prec and (1 << (p_exp + p_prec - e_f)) < m_f

    def _check_up(d_val: int, p_exp: int, q_exp: int) -> bool:
        _, m_f, e_f = certified_pow_upper_trace(3, q_exp, p_prec)
        return e_f <= p_exp + p_prec and (d_val + 1) * m_f < d_val * (1 << (p_exp + p_prec - e_f))

    # 1. Hercher (2023) exact world record under Barina 2021 (2^68)
    p21, q21, d21 = 10439860591, 6586818670, 98783722262
    p22, q22 = 103768467013, 65470613321
    k_hercher = q21 + q22
    s_hercher = 114208327604
    hercher_ok = (
        p21 * q22 == p22 * q21 + 1
        and _check_lo(p22, q22)
        and _check_up(d21, p21, q21)
        and q21 * (d21 + 1) <= 3 * (1 << 68)
        and _check_lo(s_hercher - 1, k_hercher)
    )

    # 2. Global 1 <= m <= 77 under Barina 2021 (2^68) + LMN 1995 (5-step certified ladder)
    steps_68 = [
        (630138897, 397573379, 9809721694, 6189245291, 9447912345),
        (267731211425355, 168919587247987, 83130157078217, 52449289519716, 116814325900740),
        (78285710594523935, 49392784093569421, 9881527843552324, 6234549927241963, 14335084915425226),
        (206745572560704147, 130441933147714940, 423372672964960618, 267118416222671843, 557640174953178857),
        (325919355854421968365, 205632218873398596256, 12261796429850908150604, 7736332199829210068325, 11350000000000000000000),
    ]
    num77, den77 = height_exponent(77, 41, 65)
    k_lo = 1
    m77_ok = True
    for idx, (p_u, q_u, p_l, q_l, d_u) in enumerate(steps_68):
        t_eff = (1 << 90) - 1 if idx == 4 else (1 << 68)
        if idx == 4:
            m77_ok = m77_ok and (den77 * 90 <= num77 * k_lo)
        m77_ok = (
            m77_ok
            and (p_u * q_l == p_l * q_u + 1)
            and _check_lo(p_l, q_l)
            and _check_up(d_u, p_u, q_u)
            and (77 * q_u <= t_eff)
            and (77 * q_u * (d_u + k_lo) <= k_lo * t_eff)
        )
        k_lo = q_u + q_l
    m77_ok = m77_ok and ((107 * (72 + 3) ** 2 // 4 + 77 + 4) * den77 <= num77 * (1 << 72))

    # 3. Global 1 <= m <= 82 under Barina 2025 (2^71) + LMN 1995 (5-step certified ladder)
    steps_71 = [
        (630138897, 397573379, 9809721694, 6189245291, 9447912345),
        (600251839738223, 378716745326851, 83130157078217, 52449289519716, 359823283983389),
        (186982516873599499, 117972833293231014, 9881527843552324, 6234549927241963, 81635823109231316),
        (630118245525664765, 397560349370386783, 6724555128221608268, 4242721909926539673, 6592538796884170128),
        (325919355854421968365, 205632218873398596256, 12261796429850908150604, 7736332199829210068325, 11350000000000000000000),
    ]
    num82, den82 = height_exponent(82, 41, 65)
    k_lo = 1
    m82_ok = True
    for idx, (p_u, q_u, p_l, q_l, d_u) in enumerate(steps_71):
        t_eff = (1 << 105) - 1 if idx == 4 else (1 << 71)
        if idx == 4:
            m82_ok = m82_ok and (den82 * 105 <= num82 * k_lo)
        m82_ok = (
            m82_ok
            and (p_u * q_l == p_l * q_u + 1)
            and _check_lo(p_l, q_l)
            and _check_up(d_u, p_u, q_u)
            and (82 * q_u <= t_eff)
            and (82 * q_u * (d_u + k_lo) <= k_lo * t_eff)
        )
        k_lo = q_u + q_l
    m82_ok = (
        m82_ok
        and ((107 * (72 + 3) ** 2 // 4 + 82 + 4) * den82 <= num82 * k_lo)
        and ((107 * (73 + 3) ** 2 // 4 + 82 + 4) * den82 <= num82 * (1 << 73))
    )

    return {
        "hercher_2023_ok": hercher_ok,
        "hercher_min_K": k_hercher,
        "hercher_min_S": s_hercher,
        "hercher_min_standard_steps": k_hercher + s_hercher,
        "barina68_m1_to_77_ok": m77_ok,
        "barina68_max_m_excluded": 77 if m77_ok else 0,
        "barina71_m1_to_82_ok": m82_ok,
        "barina71_max_m_excluded": 82 if m82_ok else 0,
    }


def verify_sharp_korec_793_certificate() -> dict[str, object]:
    """Verify Korec theta = 793/1000 = 0.793 and multi-stage sub-polynomial milestones (Doc 14)."""
    a_val, b_val, r_val, c_val, d_val = 10013103, 10000000, 839, 793, 1000
    rd = r_val * d_val
    _, m_b, e_b = certified_pow_upper_trace(b_val, r_val, 192)
    _, m_a, e_a = certified_pow_lower_trace(a_val, r_val, 192)
    weight_ok = e_b <= e_a and 3 * m_b <= (m_a << (e_a - e_b))

    _, m_ab, e_ab = certified_pow_upper_trace(a_val + b_val, rd, 192)
    _, m_2b, e_2b = certified_pow_lower_trace(2 * b_val, rd, 192)
    decay_ok = e_ab <= c_val + e_2b and m_ab < (m_2b << (c_val + e_2b - e_ab))

    milestones_ok = (
        10 * (4**11) < 5**11
        and 100 * (4**21) < 5**21
        and 1000 * (4**31) < 5**31
    )
    return {
        "theta": Fraction(c_val, d_val),
        "theta_float": c_val / d_val,
        "gap_to_log4_3": (c_val / d_val) - (math.log(3) / math.log(4)),
        "weight_cert_ok": weight_ok,
        "decay_cert_ok": decay_ok,
        "subpoly_milestones_ok": milestones_ok,
        "stages_for_n_0_1": 11,
        "stages_for_n_0_01": 21,
        "stages_for_n_0_001": 31,
    }


def verify_omega_and_deep_repunits() -> dict[str, object]:
    """Verify omega(3^s) >= 4 (s >= 5), > 63.09% density cert, and N=255 repunit collapse (Doc 15)."""
    le3_exponents = [s for s in range(0, 501) if popcount(3**s) <= 3]
    omega_ok = le3_exponents == [0, 1, 2, 4]

    _, m_n, e_n = certified_pow_upper_trace(300001, 6309, 192)
    _, m_d, e_d = certified_pow_lower_trace(100000, 6309, 192)
    density_6309_ok = e_n <= 10000 + e_d and m_n < (m_d << (10000 + e_d - e_n))

    repunit_table = [
        mersenne_power_post_peak_collapse(127, u=1),
        mersenne_power_post_peak_collapse(255, u=1),
        mersenne_power_post_peak_collapse(63, u=3),
        mersenne_power_post_peak_collapse(127, u=3),
        mersenne_power_post_peak_collapse(255, u=3),
        mersenne_power_post_peak_collapse(255, u=5),
    ]
    return {
        "omega_le3_classification_0_to_500": le3_exponents,
        "omega_ge4_for_s_ge5_ok": omega_ok,
        "density_6309_floor_100k_ok": density_6309_ok,
        "deep_repunit_collapses": repunit_table,
    }


def verify_cycle_denominator_arithmetic() -> dict[str, object]:
    """Verify Gersonides twin, Mod-24 denominator lock, and 21.69B-digit threshold (Doc 16)."""
    gersonides_twin_sols = [
        (k, s)
        for k in range(0, 40)
        for s in range(0, 65)
        if (1 << s) == (3**k) + 1
    ]
    mod24_residues = sorted(
        {((1 << s) - (3**k)) % 24 for k in range(94, 102) for s in range(149, 165) if (1 << s) > (3**k)}
    )
    k_hercher = 72057431991
    decimal_digits_floor = int(k_hercher * math.log10(2))
    return {
        "gersonides_twin_solutions": gersonides_twin_sols,
        "gersonides_twin_ok": gersonides_twin_sols == [(0, 1), (1, 2)],
        "allowed_mod24_residues": mod24_residues,
        "mod24_lock_ok": mod24_residues == [5, 7, 13, 23],
        "barina_denom_min_bits": k_hercher,
        "barina_denom_min_decimal_digits": decimal_digits_floor,
    }
