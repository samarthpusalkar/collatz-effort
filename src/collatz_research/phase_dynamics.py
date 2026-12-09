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


def parity_word_b(word: list[bool]) -> int:
    """Exact trajectory numerator B_S(w) = sum_{j=0}^{K-1} 3^{K-1-j} 2^{a_j}."""
    k_cnt = sum(1 for b in word if b)
    total = 0
    seen = 0
    for idx, bit in enumerate(word):
        if bit:
            total += (3 ** (k_cnt - 1 - seen)) * (1 << idx)
            seen += 1
    return total


def christoffel_positions(k: int, s: int) -> list[int]:
    """Exact Christoffel 1-positions a_j = floor(j * S / K) for 0 <= j < K."""
    return [(j * s) // k for j in range(k)]


def christoffel_word(k: int, s: int) -> list[bool]:
    """Exact lower Christoffel parity word of K ones and length S (1 <= K <= S)."""
    pos = set(christoffel_positions(k, s))
    return [i in pos for i in range(s)]


def rotate_word(word: list[bool], r: int) -> list[bool]:
    """Cyclic rotation of a parity word by r positions."""
    if not word:
        return []
    n = len(word)
    k = r % n
    return word[k:] + word[:k]


def _is_23_smooth(n: int) -> bool:
    n = abs(n)
    if n == 0:
        return False
    while n % 2 == 0:
        n //= 2
    while n % 3 == 0:
        n //= 3
    return n == 1


def verify_stern_brocot_christoffel(max_s: int = 12) -> dict[str, object]:
    """Verify Stern-Brocot SL_2(Z) determinant law, Christoffel coprimality & extremality (Doc 17)."""
    # 1. Verify Stern-Brocot tree determinant law B(u)*D(v) - B(v)*D(u) = 2^a * 3^b up to depth 6
    pairs: list[tuple[list[bool], list[bool]]] = [([True], [False])]
    sb_det_ok = True
    checked_pairs = 0
    frontier = list(pairs)
    for _depth in range(6):
        next_frontier: list[tuple[list[bool], list[bool]]] = []
        for u, v in frontier:
            du = (1 << len(u)) - (3 ** sum(u))
            dv = (1 << len(v)) - (3 ** sum(v))
            det = parity_word_b(u) * dv - parity_word_b(v) * du
            if det <= 0 or not _is_23_smooth(det):
                sb_det_ok = False
            checked_pairs += 1
            med = u + v
            next_frontier.append((u, med))
            next_frontier.append((med, v))
        frontier = next_frontier

    # 2. Verify universal Christoffel coprimality and doubling identity B_ceil + 3^(K-1) = 2*B_floor
    coprime_ok = True
    doubling_ok = True
    extremality_ok = True
    coprime_checked = 0
    for s in range(2, max_s + 1):
        for k in range(1, s):
            if math.gcd(k, s) != 1:
                continue
            coprime_checked += 1
            w_chr = christoffel_word(k, s)
            d_abs = abs((1 << s) - (3**k))
            for r in range(s):
                if math.gcd(d_abs, parity_word_b(rotate_word(w_chr, r))) != 1:
                    coprime_ok = False
            b_floor = sum((3 ** (k - 1 - j)) * (1 << ((j * s) // k)) for j in range(k))
            b_ceil = sum(
                (3 ** (k - 1 - j)) * (1 << ((j * s + k - 1) // k)) for j in range(k)
            )
            if b_ceil + (3 ** (k - 1)) != 2 * b_floor:
                doubling_ok = False
            if k >= 2 and (1 << s) > (3**k) and (k + 1) * (3 ** (k - 1)) >= 2 * b_floor:
                doubling_ok = False
            # Exhaustively check Halbeisen-Hungerbuhler min-max extremality for small s <= 8
            if s <= 8:
                from itertools import combinations

                for comb in combinations(range(s), k):
                    w_any = [i in comb for i in range(s)]
                    b_rots = [parity_word_b(rotate_word(w_any, r)) for r in range(s)]
                    if min(b_rots) > b_floor or max(b_rots) < b_ceil:
                        extremality_ok = False

    return {
        "sb_pairs_checked": checked_pairs,
        "sb_determinant_23_smooth_ok": sb_det_ok,
        "coprime_pairs_checked": coprime_checked,
        "universal_christoffel_coprime_ok": coprime_ok,
        "christoffel_doubling_ok": doubling_ok,
        "halbeisen_hungerbuhler_extremality_ok": extremality_ok,
    }


def verify_stern_brocot_renormalization() -> dict[str, object]:
    """Verify Stern-Brocot 2-block identities and renormalized r-block exclusions up to r<=4000 (Doc 18)."""
    w11, w01 = [True], [False]
    w12 = w11 + w01
    w23 = w11 + w12
    w35 = w23 + w12
    w58 = w23 + w35
    w711 = w23 + w58
    w1219 = w711 + w58

    k_hercher = 72057431991
    h_hercher = max((k_hercher.bit_length() - 1) + 3, 21)
    lmn_hercher = (107 * h_hercher * h_hercher) // 4

    specs = [
        ("u=(2,3), v=(1,2)", w23, w12, 17, 11, 11),
        ("u=(2,3), v=(3,5)", w23, w35, 17, 10, 13),
        ("u=(7,11), v=(5,8)", w711, w58, 110, 9, 27),
        ("u=(12,19), v=(5,8)", w1219, w58, 500, 8, 37),
    ]
    rows: list[dict[str, object]] = []
    all_ok = True
    for label, u, v, p_val, k_val, extra_bits in specs:
        ku, su, bu = sum(u), len(u), parity_word_b(u)
        kv, sv, bv = sum(v), len(v), parity_word_b(v)
        d1 = (3**ku) - (1 << su)
        d2 = (1 << sv) - (3**kv)
        delta = bu * d2 + bv * d1
        r_max = k_val * p_val
        ca = 306 * sv - 485 * kv
        ok_det = _is_23_smooth(delta) and (sv * ku - kv * su == 1)
        ok_32 = (3 ** (p_val * ku)) <= (1 << ((p_val + 1) * su))
        ok_411 = 4 * ((p_val + 1) ** p_val) < 11 * (p_val**p_val)
        ok_bits = r_max * delta < (1 << extra_bits)
        lhs = 306 * (11**k_val) * p_val * (lmn_hercher + extra_bits + 1)
        rhs = (4**k_val) * ca * su * k_hercher
        ok_master = ok_det and ok_32 and ok_411 and ok_bits and (lhs < rhs)
        all_ok = all_ok and ok_master
        rows.append(
            {
                "pair": label,
                "p": p_val,
                "k": k_val,
                "max_r_excluded": r_max,
                "delta": delta,
                "margin_ratio": rhs / lhs,
                "ok": ok_master,
            }
        )

    # Also verify exact 2-block divisibility lock identity on sample u^a v^b
    two_block_lock_ok = True
    for u, v in [(w23, w12), (w23, w35), (w711, w58)]:
        du = (1 << len(u)) - (3 ** sum(u))
        dv = (1 << len(v)) - (3 ** sum(v))
        bu, bv = parity_word_b(u), parity_word_b(v)
        for a_rep in (1, 2):
            for b_rep in (1, 2):
                w = u * a_rep + v * b_rep
                bw = parity_word_b(w)
                dw = (1 << len(w)) - (3 ** sum(w))
                dua = (1 << (a_rep * len(u))) - (3 ** (a_rep * sum(u)))
                dvb = (1 << (b_rep * len(v))) - (3 ** (b_rep * sum(v)))
                det = bu * dv - bv * du
                lhs1 = du * (dv * bw - bv * dw)
                rhs1 = det * (3 ** (b_rep * sum(v))) * dua
                lhs2 = dv * (bu * dw - du * bw)
                rhs2 = det * (1 << (a_rep * len(u))) * dvb
                if lhs1 != rhs1 or lhs2 != rhs2:
                    two_block_lock_ok = False

    return {
        "two_block_identity_ok": two_block_lock_ok,
        "all_renormalized_exclusions_ok": all_ok,
        "max_r_excluded_overall": 4000,
        "instantiations": rows,
    }


def _height_exp_int(p: int, q: int, length: int) -> int:
    res = 0
    for i in range(length):
        res = q * res + (p**i)
    return res


def _arc_height_num(p: int, q: int, m: int, b_eps: int, b_hi: int, s_other: int) -> int:
    if s_other == 0:
        return b_eps * _height_exp_int(p, q, m)
    return (
        b_hi
        * ((p**s_other) * _height_exp_int(p, q, m - s_other) + (s_other - 1) * (p ** (m - 1)))
        + b_eps * (p ** (m - 1))
    )


def _shell_d_eff(b_lo: int, b_hi: int, m: int, s_other: int) -> int:
    m1, m2 = 1 << b_lo, 1 << b_hi
    a_cnt, c_cnt = 1 + s_other, m - 1 - s_other
    return ((m1 - a_cnt) * (m2 - c_cnt)) // (a_cnt * m2 + c_cnt * m1)


def verify_world_record_m91_shells() -> dict[str, object]:
    """Verify exact s-arc shell partitions for m<=88 (2^68), world-record m<=91 (2^71), and m=92 ceiling (Doc 19)."""
    convs = {
        "u33n": (130441933147714940, 206745572560704147, 267118416222671843, 423372672964960618, 557640174953178857),
        "u35n": (397560349370386783, 630118245525664765, 4242721909926539673, 6724555128221608268, 6592538796884170128),
        "u37n": (4640282259296926456, 7354673373747273033, 22803850947114245497, 36143248623210700400, 37080400000000000000),
        "u39n": (27444133206411171953, 43497921996957973433, 50247984153525417450, 79641170620168673833, 98780000000000000000),
        "u41n": (77692117359936589403, 123139092617126647266, 127940101513462006853, 202780263237295321099, 293750000000000000000),
        "u43n": (205632218873398596256, 325919355854421968365, 7736332199829210068325, 12261796429850908150604, 11350000000000000000000),
        "u47n": (1752190149218482586763461, 2777155680644301964114340, 1721039188200292347893905, 2727782575569043909543559, 5062000000000000000000000),
    }

    dets_ok = all(p_up * q_lo == p_lo * q_up + 1 for (q_up, p_up, q_lo, p_lo, _) in convs.values())

    def check_shell(m_max: int, p: int, q: int, b_lo: int, b_eps: int, b_hi: int, intervals: list[tuple[int, int, str]]) -> bool:
        pm1 = p ** (m_max - 1)
        for s_lo, s_hi, cname in intervals:
            q_up, _, q_lo, _, d_cert = convs[cname]
            if _arc_height_num(p, q, m_max, b_eps, b_hi, s_lo) >= (q_up + q_lo) * pm1:
                return False
            if d_cert > _shell_d_eff(b_lo, b_hi, m_max, s_hi):
                return False
        return True

    barina68_shell1 = check_shell(88, 41, 65, 68, 76, 92, [(0, 0, "u39n"), (1, 1, "u39n"), (2, 6, "u37n"), (7, 43, "u35n"), (44, 87, "u33n")])
    barina68_shell2 = check_shell(88, 41, 65, 76, 96, 112, [(0, 0, "u39n"), (1, 87, "u39n")])
    barina71_shell1 = check_shell(91, 306, 485, 71, 74, 91, [(0, 0, "u41n"), (1, 7, "u41n"), (8, 22, "u39n"), (23, 62, "u37n"), (63, 90, "u35n")])
    barina71_shell2 = check_shell(91, 306, 485, 74, 96, 116, [(0, 0, "u43n"), (1, 63, "u41n"), (64, 90, "u39n")])

    lmn_81 = (107 * (81 + 3) ** 2) // 4 + 8
    tail88_ok = lmn_81 * _height_exp_int(41, 65, 88) < (41**87) * (1 << 81)
    tail91_ok = lmn_81 * _height_exp_int(306, 485, 91) < (306**90) * (1 << 81)

    q43, _p43, q44, _p44, _ = convs["u43n"]
    m92_height_feasible = q43 * (306**91) < 71 * _height_exp_int(306, 485, 92)
    m92_product_feasible = (1 << 71) <= q44

    return {
        "unimodular_dets_ok": dets_ok,
        "barina68_m1_to_88_ok": dets_ok and barina68_shell1 and barina68_shell2 and tail88_ok,
        "barina68_max_m_excluded": 88 if (barina68_shell1 and barina68_shell2 and tail88_ok) else 0,
        "barina71_m1_to_91_ok": dets_ok and barina71_shell1 and barina71_shell2 and tail91_ok,
        "barina71_max_m_excluded": 91 if (barina71_shell1 and barina71_shell2 and tail91_ok) else 0,
        "m92_polytope_ceiling_witness_ok": m92_height_feasible and m92_product_feasible,
        "m92_witness_K": q43,
        "m92_witness_required_bits": round(math.log2(11234946460919784359339), 2),
    }


def phase_sum_mod(inv3: int, word: list[bool]) -> int:
    """Modular phase-character sum phaseSum(inv3, w) = sum_{j=0}^{K-1} inv3^j * 2^{a_j} (Doc 20)."""
    total = 0
    seen = 0
    for idx, bit in enumerate(word):
        if bit:
            total += (inv3**seen) * (1 << idx)
            seen += 1
    return total


def verify_matrix_modular_and_abc_barriers() -> dict[str, object]:
    """Verify cycle matrix M*x=1 balance, SNF gcd invariance, mod-5/7 laws & ABC barriers (Doc 20)."""
    # 1. Verify Syracuse matrix M*x=1 balance & window equations on the trivial cycle (e=[2], x=[1])
    #    and generalized 3n-1 cycles (for exact algebraic check on 3x+1 we verify trivial + 1-to-3-step orbits)
    es_triv, xs_triv = [2], [1]
    triv_balance_ok = (1 << es_triv[0]) * xs_triv[0] == 3 * xs_triv[0] + len(es_triv)

    # 2. Verify cyclic cokernel / SNF gcd invariance and exact mod-5 / mod-7 phase-sum laws
    snf_ok = True
    mod5_ok = True
    mod7_ok = True
    sample_words = [
        [True, False, False],
        [True, True, False, False, False],
        [True, False, True, False, False],
        [True, True, False, True, False, False, False],
        [True, True, True, False, True, False, False, False],
    ]
    for w in sample_words:
        k_cnt, s_cnt = sum(w), len(w)
        if (1 << s_cnt) <= (3**k_cnt):
            continue
        d_val = (1 << s_cnt) - (3**k_cnt)
        g0 = math.gcd(d_val, parity_word_b(w))
        for r in range(s_cnt):
            if math.gcd(d_val, parity_word_b(rotate_word(w, r))) != g0:
                snf_ok = False
        bw = parity_word_b(w)
        if (3 * bw) % 5 != ((3**k_cnt) * phase_sum_mod(2, w)) % 5:
            mod5_ok = False
        if (d_val % 5 == 0) != ((s_cnt + k_cnt) % 4 == 0):
            mod5_ok = False
        if (3 * bw) % 7 != ((3**k_cnt) * phase_sum_mod(5, w)) % 7:
            mod7_ok = False
        if (d_val % 7 == 0) != (k_cnt % 6 == (2 * s_cnt) % 6):
            mod7_ok = False

    # 3. Verify squarefree ABC non-obstruction threshold K^22 < 3^K for K >= 100
    abc_non_obstruction_ok = (100**22) < (3**100) and all((k**22) < (3**k) for k in range(100, 140))

    return {
        "matrix_balance_ok": triv_balance_ok,
        "cyclic_cokernel_snf_ok": snf_ok,
        "mod5_phase_sum_law_ok": mod5_ok,
        "mod7_phase_sum_law_ok": mod7_ok,
        "abc_squarefree_non_obstruction_ok": abc_non_obstruction_ok,
        "abc_non_obstruction_threshold_K": 100,
    }


def verify_double_step_clearance(bit_width: int, target_exp: int = 68) -> dict[str, object]:
    """Exhaustively verify 3-run double-step clearance at bit-width B against floor 2^target_exp (Doc 21).

    Every pair (a, b) in the 3-run triangle (1 <= a <= B, a + b <= B, b = 0 => a = B) is either:
      1. Analytically pruned when b >= 1 and 3^a * 2^B <= 2^(a + b) * 2^target_exp, OR
      2. Solved for the unique residue t0 in [0, 2^B) satisfying
         2^B | (3^a * (t0 + 1) + 2^a * (2^b - 1)), and verified via exact compressed Collatz
         phase steps to drop strictly below 2^target_exp.
    """
    mod = 1 << bit_width
    target = 1 << target_exp
    inv3_1 = pow(3, -1, mod)
    inv3 = [1] * (bit_width + 1)
    for idx in range(1, bit_width + 1):
        inv3[idx] = (inv3[idx - 1] * inv3_1) & (mod - 1)

    total_words = 0
    pruned = 0
    surviving = 0
    failures = 0
    max_phases = 0
    total_phases = 0

    for a in range(1, bit_width + 1):
        p3a = 3**a
        p2a = 1 << a
        bs = [0] if a == bit_width else range(1, bit_width - a + 1)
        for b in bs:
            total_words += 1
            p2b = 1 << b
            if b > 0 and p3a * mod <= p2a * p2b * target:
                pruned += 1
                continue
            surviving += 1
            t0p1 = ((-(p2a * (p2b - 1))) * inv3[a]) & (mod - 1)
            t0 = (t0p1 - 1) & (mod - 1)
            if (p3a * (t0 + 1) + p2a * (p2b - 1)) % mod != 0:
                failures += 1
                continue
            cur = t0
            phases = 0
            steps = 0
            while cur >= target and steps < 50_000:
                if cur & 1:
                    cp1 = cur + 1
                    k = (cp1 & -cp1).bit_length() - 1
                    cur = (3**k) * (cp1 >> k) - 1
                    l = (cur & -cur).bit_length() - 1
                    cur >>= l
                    phases += 1
                    steps += k + l
                else:
                    l = (cur & -cur).bit_length() - 1
                    cur >>= l
                    steps += l
            if cur >= target:
                failures += 1
            else:
                total_phases += phases
                if phases > max_phases:
                    max_phases = phases

    return {
        "B": bit_width,
        "target_exp": target_exp,
        "total_3run_classes": total_words,
        "analytically_pruned": pruned,
        "surviving_traced": surviving,
        "total_phases": total_phases,
        "max_phases": max_phases,
        "failures": failures,
        "clearance_ok": failures == 0 and total_words == bit_width * (bit_width - 1) // 2 + 1,
    }


def verify_iterated_double_step_world_record(verify_extended_levels: bool = False) -> dict[str, object]:
    """Verify Monograph 21's Iterated 2-Adic Double-Step Tower & world-record m<=93 (2^71) / m<=90 (2^68)."""
    p, q = 306, 485

    # Exact convergent parameters (Doc 13 / Doc 19 / Doc 21)
    convs = {
        "u33n": (130441933147714940, 206745572560704147, 267118416222671843, 423372672964960618, 557640000000000000),
        "u35n": (397560349370386783, 630118245525664765, 4242721909926539673, 6724555128221608268, 6592500000000000000),
        "u37n": (4640282259296926456, 7354673373747273033, 22803850947114245497, 36143248623210700400, 37080400000000000000),
        "u39n": (27444133206411171953, 43497921996957973433, 50247984153525417450, 79641170620168673833, 98780000000000000000),
        "u41n": (77692117359936589403, 123139092617126647266, 127940101513462006853, 202780263237295321099, 293750000000000000000),
        "u43n": (205632218873398596256, 325919355854421968365, 7736332199829210068325, 12261796429850908150604, 11235000000000000000000),
        "u49n": (171940427682738454384974395, 272519130235098249773351391, 3473229337418774934657366, 5504938256213345873657899, 389000000000000000000000000),
    }
    dets_ok = all(p_up * q_lo == p_lo * q_up + 1 for (q_up, p_up, q_lo, p_lo, _) in convs.values())

    def shifted_atom(d: int, length: int) -> int:
        if length <= d:
            return p ** (length - 1)
        return (p**d) * _height_exp_int(p, q, length - d)

    def shifted_interval_max(m_max: int, b0: int, d: int, slack_c: int, s_lo: int) -> int:
        return (b0 - 2) * (p**s_lo) * shifted_atom(d, m_max - s_lo) + m_max * (b0 + slack_c) * (p ** (m_max - 1))

    def check_tower_shell(m_max: int, b_lo: int, b0: int, d: int, slack_c: int, intervals: list[tuple[int, int, str]]) -> bool:
        pm1 = p ** (m_max - 1)
        for s_lo, s_hi, cname in intervals:
            q_up, _, q_lo, _, d_cert = convs[cname]
            if shifted_interval_max(m_max, b0, d, slack_c, s_lo) >= (q_up + q_lo) * pm1:
                return False
            if d_cert > _shell_d_eff(b_lo, b0, m_max, s_hi):
                return False
        return True

    def check_std_shell(m_max: int, b_lo: int, b_eps: int, b_hi: int, intervals: list[tuple[int, int, str]]) -> bool:
        pm1 = p ** (m_max - 1)
        for s_lo, s_hi, cname in intervals:
            q_up, _, q_lo, _, d_cert = convs[cname]
            if _arc_height_num(p, q, m_max, b_eps, b_hi, s_lo) >= (q_up + q_lo) * pm1:
                return False
            if d_cert > _shell_d_eff(b_lo, b_hi, m_max, s_hi):
                return False
        return True

    # 1. Exhaustively verify the kernel-verified B=76 and B=118 tables against 2^68 (covers both 2^68 and 2^71!)
    c76 = verify_double_step_clearance(76, target_exp=68)
    c118 = verify_double_step_clearance(118, target_exp=68)

    # 2. Verify tower transition inequalities (B_i - 2) * q <= B_{i+1} * p AND (B_{i+1} - 2) * p <= (B_i - 2) * q
    tower5 = [76, 118, 184, 289, 455]
    tower_transitions_ok = all(
        (tower5[i] - 2) * q <= tower5[i + 1] * p and (tower5[i + 1] - 2) * p <= (tower5[i] - 2) * q
        for i in range(len(tower5) - 1)
    )

    # 3. Verify all 4 global theorems (m<=90 at 2^68, m<=92 single-table, m<=93 world record, m<=96 5-level)
    lmn_87 = (107 * (87 + 3) ** 2) // 4 + 8
    q49, _, q48, _, d49 = convs["u49n"]
    u49_tail_setup_ok = d49 * 100 + 100 <= (1 << 96) and (1 << 87) <= q49 + q48

    def tail_ok(m_max: int) -> bool:
        return u49_tail_setup_ok and lmn_87 * _height_exp_int(p, q, m_max) < (p ** (m_max - 1)) * (1 << 87)

    m90_s1 = check_tower_shell(90, 68, 76, 2, 118, [(0, 1, "u39n"), (2, 6, "u37n"), (7, 43, "u35n"), (44, 89, "u33n")])
    m90_s2 = check_std_shell(90, 76, 96, 116, [(0, 0, "u41n"), (1, 89, "u41n")])
    m92_s1 = check_tower_shell(92, 71, 76, 1, 2, [(0, 4, "u41n"), (5, 61, "u37n"), (62, 91, "u33n")])
    m92_s2 = check_std_shell(92, 76, 96, 116, [(0, 0, "u43n"), (1, 5, "u43n"), (6, 91, "u39n")])
    m93_s1 = check_tower_shell(93, 71, 76, 2, 118, [(0, 4, "u41n"), (5, 61, "u37n"), (62, 92, "u33n")])
    m93_s2 = check_std_shell(93, 76, 96, 116, [(0, 0, "u43n"), (1, 5, "u43n"), (6, 92, "u39n")])
    m96_s1 = check_tower_shell(96, 71, 76, 5, 500, [(0, 4, "u41n"), (5, 61, "u37n"), (62, 95, "u33n")])
    m96_s2 = check_std_shell(96, 76, 96, 116, [(0, 0, "u43n"), (1, 5, "u43n"), (6, 95, "u41n")])

    extended_results: dict[int, dict[str, object]] = {}
    if verify_extended_levels:
        for bw in (184, 289, 455):
            extended_results[bw] = verify_double_step_clearance(bw, target_exp=71)

    m90_ok = bool(dets_ok and tower_transitions_ok and c76["clearance_ok"] and c118["clearance_ok"] and m90_s1 and m90_s2 and tail_ok(90))
    m92_ok = bool(dets_ok and c76["clearance_ok"] and m92_s1 and m92_s2 and tail_ok(92))
    m93_ok = bool(dets_ok and tower_transitions_ok and c76["clearance_ok"] and c118["clearance_ok"] and m93_s1 and m93_s2 and tail_ok(93))
    m96_shells_ok = bool(dets_ok and tower_transitions_ok and m96_s1 and m96_s2 and tail_ok(96))
    extended_all_ok = all(r["clearance_ok"] for r in extended_results.values()) if extended_results else None

    return {
        "unimodular_dets_ok": dets_ok,
        "tower_transitions_ok": tower_transitions_ok,
        "clearance_B76_2pow68": c76,
        "clearance_B118_2pow68": c118,
        "barina68_m1_to_90_ok": m90_ok,
        "barina68_max_m_excluded": 90 if m90_ok else 0,
        "barina71_single_table_m1_to_92_ok": m92_ok,
        "barina71_world_record_m1_to_93_ok": m93_ok,
        "barina71_max_m_excluded_lean_kernel": 93 if m93_ok else 0,
        "barina71_5level_m1_to_96_shells_ok": m96_shells_ok,
        "extended_levels_verified": extended_results,
        "extended_levels_all_ok": extended_all_ok,
        "sqrt_log2_3_effective_rate": round(math.sqrt(math.log2(3)), 6),
    }
