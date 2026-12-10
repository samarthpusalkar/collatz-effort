"""Zero-dependency SVG & ASCII plotter for the exact 2-adic stopping-time survival curve S(D).

Generates docs/assets/survival_curve.svg comparing:
  1. Exact 2-adic stopping-time survival staircase S(D) for D = 1..15 (Monograph 37),
  2. Proved Borel-Cantelli exponential envelope 9^(-D/65) (Theorem 37.3),
  3. Naive independent-step curve (64/1024)^(D/10) (illustrating deterministic coupling!),
  4. Singleton 2-adic cylinder measure 2^(-D) (Theorem 37.4 Measure-Zero Barrier).
"""

from __future__ import annotations

import math
from pathlib import Path


def surv_count(D: int) -> int:
    M = 1 << D
    cnt = 0
    for r in range(M):
        A, B = M, r
        dropped = False
        for _ in range(D):
            if B % 2 == 0:
                A //= 2
                B //= 2
            else:
                A = (3 * A) // 2
                B = (3 * B + 1) // 2
            if A <= M and A + B < M + r:
                dropped = True
                break
        if not dropped:
            cnt += 1
    return cnt


def generate_svg(out_path: Path, max_d: int = 15) -> list[tuple[int, int, int, float]]:
    rows = []
    for D in range(1, max_d + 1):
        c = surv_count(D)
        rows.append((D, c, 1 << D, c / (1 << D)))

    W, H = 820, 440
    pad_l, pad_r, pad_t, pad_b = 72, 36, 46, 58
    plot_w = W - pad_l - pad_r
    plot_h = H - pad_t - pad_b

    # Log10 y-axis from 10^-4.5 to 10^0
    y_min_log, y_max_log = -4.6, 0.05

    def sx(d: float) -> float:
        return pad_l + (d - 1.0) / (max_d - 1.0) * plot_w

    def sy(val: float) -> float:
        lg = max(y_min_log, math.log10(max(val, 1e-12)))
        return pad_t + (y_max_log - lg) / (y_max_log - y_min_log) * plot_h

    def polyline(pts: list[tuple[float, float]]) -> str:
        return " ".join(f"{x:.1f},{y:.1f}" for x, y in pts)

    # Exact staircase points
    exact_pts = [(sx(D), sy(s)) for D, _, _, s in rows]
    bc_pts = [(sx(D), sy(9.0 ** (-D / 65.0))) for D in range(1, max_d + 1)]
    naive_pts = [(sx(D), sy((64.0 / 1024.0) ** (D / 10.0))) for D in range(1, max_d + 1)]
    sing_pts = [(sx(D), sy(2.0 ** (-D))) for D in range(1, max_d + 1)]

    grid_lines = []
    for exp in (0, -1, -2, -3, -4):
        y = sy(10.0 ** exp)
        label = f"{100 * (10.0 ** exp):g}%" if exp >= -2 else f"10^{exp}"
        grid_lines.append(
            f'<line x1="{pad_l}" y1="{y:.1f}" x2="{W - pad_r}" y2="{y:.1f}" '
            f'stroke="#e2e8f0" stroke-width="1"/>'
            f'<text x="{pad_l - 10}" y="{y + 4:.1f}" text-anchor="end" '
            f'font-size="11" fill="#475569">{label}</text>'
        )
    x_ticks = []
    for D in range(1, max_d + 1):
        x = sx(D)
        x_ticks.append(
            f'<line x1="{x:.1f}" y1="{pad_t}" x2="{x:.1f}" y2="{H - pad_b}" '
            f'stroke="#f1f5f9" stroke-width="1"/>'
            f'<text x="{x:.1f}" y="{H - pad_b + 18}" text-anchor="middle" '
            f'font-size="11" fill="#475569">{D}</text>'
        )

    dots = []
    for D, _, _, s in rows:
        dots.append(
            f'<circle cx="{sx(D):.1f}" cy="{sy(s):.1f}" r="3.6" fill="#2563eb" stroke="#ffffff" stroke-width="1.2"/>'
        )

    svg = f'''<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" style="background:#ffffff;font-family:system-ui,-apple-system,sans-serif">
  <text x="{W/2:.1f}" y="26" text-anchor="middle" font-size="15" font-weight="600" fill="#0f172a">2-Adic Stopping-Time Survival Curve S(D) vs. Borel-Cantelli &amp; Naive Independence (Log Scale)</text>
  {"".join(grid_lines)}
  {"".join(x_ticks)}
  <rect x="{pad_l}" y="{pad_t}" width="{plot_w}" height="{plot_h}" fill="none" stroke="#94a3b8" stroke-width="1.2"/>
  <polyline fill="none" stroke="#dc2626" stroke-width="2" stroke-dasharray="6,4" points="{polyline(bc_pts)}"/>
  <polyline fill="none" stroke="#2563eb" stroke-width="2.6" points="{polyline(exact_pts)}"/>
  <polyline fill="none" stroke="#16a34a" stroke-width="2" stroke-dasharray="4,3" points="{polyline(naive_pts)}"/>
  <polyline fill="none" stroke="#9333ea" stroke-width="1.8" stroke-dasharray="2,3" points="{polyline(sing_pts)}"/>
  {"".join(dots)}
  <text x="{W/2:.1f}" y="{H - 14}" text-anchor="middle" font-size="12" fill="#334155">Step Horizon D (Modulus 2^D)</text>
  <text x="18" y="{H/2:.1f}" text-anchor="middle" font-size="12" fill="#334155" transform="rotate(-90 18 {H/2:.1f})">Survival Probability S(D)</text>
  <g transform="translate({pad_l + 14}, {H - pad_b - 92})">
    <rect x="0" y="0" width="330" height="82" rx="6" fill="#f8fafc" stroke="#cbd5e1"/>
    <line x1="12" y1="16" x2="36" y2="16" stroke="#2563eb" stroke-width="2.6"/>
    <text x="44" y="20" font-size="11" fill="#0f172a">Exact 2-adic survival S(D) (plateaus D=3,6,9,11,14)</text>
    <line x1="12" y1="35" x2="36" y2="35" stroke="#dc2626" stroke-width="2" stroke-dasharray="6,4"/>
    <text x="44" y="39" font-size="11" fill="#0f172a">Proved Borel-Cantelli bound 9^(-D/65) (sum &lt; 1/8)</text>
    <line x1="12" y1="54" x2="36" y2="54" stroke="#16a34a" stroke-width="2" stroke-dasharray="4,3"/>
    <text x="44" y="58" font-size="11" fill="#0f172a">Naive independent decay (64/1024)^(D/10)</text>
    <line x1="12" y1="73" x2="36" y2="73" stroke="#9333ea" stroke-width="1.8" stroke-dasharray="2,3"/>
    <text x="44" y="77" font-size="11" fill="#0f172a">Singleton cylinder cover 2^(-D) (measure 0, non-empty)</text>
  </g>
</svg>
'''
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(svg, encoding="utf-8")
    return rows


if __name__ == "__main__":
    out = Path(__file__).resolve().parent.parent / "docs" / "assets" / "survival_curve.svg"
    rows = generate_svg(out, max_d=15)
    print(f"Wrote {out}")
    for D, c, M, s in rows:
        bar = "#" * int(round(s * 50))
        print(f"  D={D:2d} | {c:5d}/{M:5d} ({100*s:5.2f}%) | {bar}")
