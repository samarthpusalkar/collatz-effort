# Collatz Conjecture Structural Research

**Lattice Geometry, Binary Carry Algebra, Unshifted Block Decomposition, and 2-Adic Wave Dynamics**

*Author: Samarth Pusalkar (2020–2026)*

This repository unifies six years of independent mathematical notes, handwritten lattice constructions, algebraic proofs, computational verification scripts, and interactive visualizations studying the structural dynamics of the Collatz ($3n + 1$) map.

---

## Research Narrative

The work progresses through five tightly connected perspectives that converge onto the same underlying $2$-adic structure:

1. **[Lattice Perspective (2020 Handwritten Notes)](docs/01-lattice-perspective.md):** Embeds integers on the lattice $g(x, -y) = 2^x(y + 1) - 1$, where the shortened odd step $(3t + 1)/2$ acts as a simple affine walk $(x, -y) \mapsto (x - 1, -(3y + 2))$ collapsing to $H(x, -y) = 3^x(y + 1) - 1$ in $2x$ standard steps. Contrasts this with the bijective $2$-adic odd-part matrix $M(r, c) = (2r + 1) \cdot 2^c$.
2. **[Binary Carry Algebra for $3x$](docs/02-binary-carry-algebra.md):** Formalizes the local binary expansion of contiguous `1`-blocks ($3G = \texttt{101}\cdots\texttt{101}_2$) and resolves inter-block carries into parallel bitwise operators (`partial_sum`, `first_order_carry`, `carry_collision`, `second_carry`).
3. **[Binary Structural Dynamics](docs/03-structural-dynamics.md):** Proves the Right-$k$ Countdown, Alternating Annihilation, the $\operatorname{rk}=1$ Division Law, the **Repunit Odd–Even Pairing Theorem** (exact coalescence of $2^k - 1$ and $2^{k+1} - 1$ at odd step $k + 1$ for every odd $k \ge 3$), the **Exact All-Singleton Preimage Characterization** of repunits, and the complete $2$-adic alternation law for isolated blocks under pure $3^s$ growth.
4. **[Unshifted Block Decomposition & Countdown Popcount](docs/04-decomposition-and-popcount.md):** Eliminates bit-shifting via $U_{n+1} = 3U_n + \operatorname{LSB}(U_n)$ to separate inert non-rightmost blocks ($G_i \cdot 3^t$) from the active rightmost block, proves exact collision timing, derives the exact countdown popcount $\omega(C^{(s)}(2^k - 1)) = \omega(3^s) + k - s - 1$, and pinpoints the irreducible $\omega(3^s)$ barrier ([OEIS A011754](https://oeis.org/A011754)).
5. **[Base-Agnostic Algebra, Binomial Waves & Density Laws](docs/05-base-agnostic-wave-model.md):** Strips away base-$2$ digits via boundary sums $\sum (2^{U_i} - 2^{L_i})$, connects $3^S = (2+1)^S$ to binary carry resolution over Pascal's triangle, constructs an implicit $2$-adic Diophantine trajectory encoding for $2^k - 1$, and proves exact window periodicity ($t = 2^{l-2}$ verified up to $l = 100$) and period-averaged bit densities (including the exact $\bmod 8$ invariant fixing bits $0$ and $2$).

---

## Theorem Index

Every theorem below has a complete proof in `docs/` and an automated computational verification in [`tests/test_theorems.py`](tests/test_theorems.py).

| ID | Theorem | Monograph |
|---|---|---|
| **1.1** | Lattice Coverage & Canonical Representation ($g(x, -y) = 2^x(y+1) - 1$) | [`01-lattice-perspective.md`](docs/01-lattice-perspective.md) |
| **1.2** | Lattice Step Law ($T(g(x, -y)) = g(x - 1, -(3y + 2))$) | [`01-lattice-perspective.md`](docs/01-lattice-perspective.md) |
| **1.3** | Iterated Lattice Collapse ($H(x, -y) = 3^x(y + 1) - 1$ in $2x$ steps) | [`01-lattice-perspective.md`](docs/01-lattice-perspective.md) |
| **2.1–2.3** | Isolated $3G$ Expansion, First-Order Carry & Second-Order Collision | [`02-binary-carry-algebra.md`](docs/02-binary-carry-algebra.md) |
| **3.1** | Right-$k$ Countdown ($\operatorname{rk}(x) = k \ge 2 \Rightarrow \nu_2 = 1,\; \operatorname{rk}(C(x)) = k - 1$) | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) |
| **3.2–3.4** | Alternating Annihilation, $\operatorname{rk}=1$ Division Law & Repunit First Step | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) |
| **3.5** | Equivalence of Collatz to Repunit Reachability & Strict Descent | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) |
| **3.6** | Repunit Odd–Even Pairing ($C^{(k+1)}(2^k-1) = C^{(k+1)}(2^{k+1}-1)$ for odd $k \ge 3$) | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) |
| **3.7** | Exact All-Singleton Preimage Characterization of Repunits | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) |
| **3.8** | Complete $2$-Adic Alternation of $\operatorname{rk}(3^s(2^k - 1))$ via LTE | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) |
| **4.1–4.2** | Unshifted Collatz Recurrence & Multi-Block Additive Decomposition | [`04-decomposition-and-popcount.md`](docs/04-decomposition-and-popcount.md) |
| **4.3–4.4** | Isolated Trailing-Zero Countdown & Inter-Block Collision Timing Law | [`04-decomposition-and-popcount.md`](docs/04-decomposition-and-popcount.md) |
| **4.5** | Exact Countdown Popcount ($\omega(C^{(s)}(2^k-1)) = \omega(3^s) + k - s - 1$) | [`04-decomposition-and-popcount.md`](docs/04-decomposition-and-popcount.md) |
| **5.1–5.2** | Repunit Decay ($2k$ steps to $3^k - 1$) & Implicit $2$-Adic Diophantine Encoding | [`05-base-agnostic-wave-model.md`](docs/05-base-agnostic-wave-model.md) |
| **5.3** | Isolated Window Period ($2^{l-2}$) & Exact $\bmod 8$ Density ($\rho(l) = \frac{1}{2} + \frac{1}{l}$) | [`05-base-agnostic-wave-model.md`](docs/05-base-agnostic-wave-model.md) |
| **5.4** | Linear Carry Superposition & Continuous $\operatorname{rk}$ Carry Annihilation | [`05-base-agnostic-wave-model.md`](docs/05-base-agnostic-wave-model.md) |

---

## Repository Structure

```text
.
├── docs/
│   ├── 01-lattice-perspective.md        # Formalized 2020 handwritten notes + digitized grid
│   ├── 02-binary-carry-algebra.md       # 3x block expansion & bitwise carry synthesis
│   ├── 03-structural-dynamics.md        # Core odd-map, repunit, and lk theorems
│   ├── 04-decomposition-and-popcount.md # Unshifted decomposition, collisions, ω(3^s) barrier
│   ├── 05-base-agnostic-wave-model.md   # Binomial waves, Diophantine encoding & density laws
│   └── scans/                           # Original 2020 handwritten PDF scans (archival)
├── src/collatz_research/                # Zero-dependency Python >=3.10 research library & CLI
│   ├── core.py
│   ├── lattice.py
│   ├── binary_algebra.py
│   ├── decomposition.py
│   ├── waves.py
│   └── cli.py
├── experiments/
│   ├── structural_study.py              # Reproducible empirical studies (overshoot, attractors, lk)
│   └── visualize_binomial.py            # Terminal visualizer for (2 + 1)^S Pascal expansion
├── tests/
│   └── test_theorems.py                 # Automated verification suite for all theorems
├── visualizer/
│   └── index.html                       # Interactive dual-grid HTML5 visualizer (no server needed)
├── CITATION.cff
├── LICENSE                              # MIT (code)
├── LICENSE-DOCS                         # CC BY 4.0 (research notes & scans)
└── pyproject.toml
```

---

## Quick Start

Requires only **Python 3.10+** (no third-party dependencies).

### 1. Run the full theorem verification suite

```bash
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

### 2. Explore via the CLI

```bash
# Optional editable install: pip install -e .
# Or run directly with PYTHONPATH=src:
PYTHONPATH=src python3 -m collatz_research.cli lattice 27
PYTHONPATH=src python3 -m collatz_research.cli trace 31
PYTHONPATH=src python3 -m collatz_research.cli 3x 14205
PYTHONPATH=src python3 -m collatz_research.cli repunit 13 --phases
PYTHONPATH=src python3 -m collatz_research.cli window 130 100
PYTHONPATH=src python3 -m collatz_research.cli binom 5
PYTHONPATH=src python3 -m collatz_research.cli decomp 91 5
```

### 3. Run empirical studies & binomial visualizer

```bash
PYTHONPATH=src python3 experiments/structural_study.py all
PYTHONPATH=src python3 experiments/visualize_binomial.py 5 --mode upshift
```

### 4. Open the Interactive Dual-Grid Visualizer

Open [`visualizer/index.html`](visualizer/index.html) directly in any modern browser to interactively explore:
- **2020 Handwritten Lattice** $g(x, -y) = 2^x(y + 1) - 1$ (showing duplicate occurrences, step jumps $\Delta y = 2(y+1)$, and diagonal countdown walks to $H(x, -y) = 3^x(y + 1) - 1$), and
- **2-Adic Odd-Part Matrix** $M(r, c) = (2r + 1) \cdot 2^c$ (highlighting full Collatz trajectories across odd rows and powers of $2$).

---

## License

- **Code** (`src/`, `experiments/`, `tests/`, `visualizer/`): [MIT License](LICENSE)
- **Research Documentation & Handwritten Scans** (`docs/`): [CC BY 4.0](LICENSE-DOCS)
