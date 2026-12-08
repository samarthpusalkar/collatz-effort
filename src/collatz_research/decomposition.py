"""Unshifted block decomposition, LSB collision timing, and countdown popcount (Theorems 4.1 - 4.5)."""

from __future__ import annotations

from dataclasses import dataclass

from .core import collatz_odd_step, decompose_blocks, lsb, odd_part, popcount, v2


@dataclass(frozen=True)
class DecompositionResult:
    """Result of evolving an odd integer ``x`` for ``steps`` via Theorem 4.2."""

    start_odd: int
    steps: int
    non_rf_sum: int
    non_rf_evolved: int
    rf_evolved: int
    unshifted_total: int
    trimmed_value: int
    trailing_zeros: int


@dataclass(frozen=True)
class CollisionStepRecord:
    """Per-step record comparing global LSB vs isolated rightmost-block local LSB."""

    step: int
    global_v2: int
    local_v2: int
    diverged: bool


def decompose_unshifted_collatz(x: int, steps: int) -> DecompositionResult:
    """Evolve ``x`` for ``steps`` odd Collatz steps via Theorem 4.2 (global LSB coupling)."""
    if steps < 0:
        raise ValueError("steps must be non-negative.")
    x_odd = odd_part(x)
    blocks_ltr = decompose_blocks(x_odd).block_values_ltr

    if len(blocks_ltr) == 1:
        non_rf_sum = 0
        rf = blocks_ltr[0]
        for _ in range(steps):
            rf = 3 * rf + lsb(rf)
        non_rf_evolved = 0
        total = rf
    else:
        non_rf_sum = sum(blocks_ltr[:-1])
        rf = blocks_ltr[-1]
        pow3 = 1
        for _ in range(steps):
            global_total = non_rf_sum * pow3 + rf
            rf = 3 * rf + lsb(global_total)
            pow3 *= 3
        non_rf_evolved = non_rf_sum * pow3
        total = non_rf_evolved + rf

    tz = v2(total)
    return DecompositionResult(
        start_odd=x_odd,
        steps=steps,
        non_rf_sum=non_rf_sum,
        non_rf_evolved=non_rf_evolved,
        rf_evolved=rf,
        unshifted_total=total,
        trimmed_value=total >> tz,
        trailing_zeros=tz,
    )


def naive_independent_decomposition(x: int, steps: int) -> int:
    """Evolve non-rf by ``3^steps`` and rf by its LOCAL LSB only (exact before collision, Theorem 4.4)."""
    x_odd = odd_part(x)
    blocks_ltr = decompose_blocks(x_odd).block_values_ltr
    non_rf_sum = sum(blocks_ltr[:-1])
    rf = blocks_ltr[-1]
    for _ in range(steps):
        rf = 3 * rf + lsb(rf)
    total = non_rf_sum * (3**steps) + rf
    return total >> v2(total)


def track_lsb_divergence(x: int, max_steps: int = 50) -> list[CollisionStepRecord]:
    """Track step-by-step when ``LSB(U_s)`` first diverges from local ``LSB(R_s)`` (Theorem 4.4)."""
    x_odd = odd_part(x)
    blocks_ltr = decompose_blocks(x_odd).block_values_ltr
    if len(blocks_ltr) <= 1:
        return []

    non_rf_sum = sum(blocks_ltr[:-1])
    rf = blocks_ltr[-1]
    pow3 = 1
    records: list[CollisionStepRecord] = []

    for step in range(max_steps):
        global_total = non_rf_sum * pow3 + rf
        g_lsb = lsb(global_total)
        l_lsb = lsb(rf)
        g_v2 = v2(g_lsb)
        records.append(
            CollisionStepRecord(
                step=step,
                global_v2=g_v2,
                local_v2=v2(l_lsb),
                diverged=(g_lsb != l_lsb),
            )
        )
        if (global_total >> g_v2) == 1:
            break
        rf = 3 * rf + g_lsb
        pow3 *= 3

    return records


def first_collision_step(x: int, max_steps: int = 200) -> int | None:
    """Return the first step ``s`` where ``LSB(U_s) != LSB(R_s)``, or None if no collision occurs."""
    for rec in track_lsb_divergence(x, max_steps=max_steps):
        if rec.diverged:
            return rec.step
    return None


def countdown_popcount_formula(k: int, s: int) -> int:
    """Exact popcount ``omega(C^(s)(2^k - 1))`` during countdown ``0 <= s < k`` (Theorem 4.5)."""
    if k < 1 or not (0 <= s < k):
        raise ValueError("Requires k >= 1 and 0 <= s < k.")
    if s == 0:
        return k
    return popcount(3**s) + k - s - 1


def predict_pure_3s_rk(k: int, s: int) -> int | None:
    """Predict ``rk(3^s * (2^k - 1))`` via Theorem 3.8.

    Returns exact integer value whenever ``s`` is odd or ``v2(s/2) + 3 != k``;
    returns ``None`` at the cancellation boundary ``v2(s/2) + 3 == k`` (where ``rk >= k + 1``).
    """
    if k < 2 or s < 1:
        raise ValueError("Requires k >= 2 and s >= 1.")
    if s % 2 == 1:
        return 1
    val = v2(s // 2) + 3
    if val < k:
        return val
    if val > k:
        return k
    return None


def recursive_phase_summary(x: int, max_phases: int = 20) -> list[dict[str, object]]:
    """Decompose an odd trajectory into alternating countdown phases and ``rk=1`` collapse events."""
    cur = odd_part(x)
    phases: list[dict[str, object]] = []
    step = 0

    while cur > 1 and len(phases) < max_phases:
        decomp = decompose_blocks(cur)
        rk = decomp.rk
        start_val = cur
        countdown_steps = max(0, rk - 1)
        for _ in range(countdown_steps):
            cur, _ = collatz_odd_step(cur)
            step += 1
        pre_event = cur
        pre_decomp = decompose_blocks(pre_event)
        nxt, tz = collatz_odd_step(pre_event)
        step += 1
        post_decomp = decompose_blocks(nxt)
        phases.append(
            {
                "phase": len(phases) + 1,
                "start_val": start_val,
                "start_rk": rk,
                "countdown_steps": countdown_steps,
                "rk1_val": pre_event,
                "rk1_blocks": pre_decomp.lengths,
                "rk1_gaps": list(pre_decomp.gaps),
                "event_tz": tz,
                "post_val": nxt,
                "post_blocks": post_decomp.lengths,
                "cumulative_odd_steps": step,
            }
        )
        cur = nxt

    return phases
