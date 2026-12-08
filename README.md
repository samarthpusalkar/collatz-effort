# Collatz Conjecture Structural Research

**Lattice Geometry, Binary Carry Algebra, 2-Adic Wave Dynamics, Tao 3-Adic Duality, Dual Lattice Cycles & Lean 4 Formal Verification**

*Author: Samarth Pusalkar (2020–2026)*

This repository unifies six years of independent mathematical notes, handwritten lattice constructions, algebraic proofs, a **pure Lean 4 formal verification library (zero `sorry`, zero custom axioms)**, zero-dependency Python verification scripts, and interactive visualizations studying the structural dynamics of the Collatz ($3n + 1$) map.

> **Scientific Integrity Note:** The full Collatz Conjecture remains an **open problem in mathematics**. Every theorem listed in the index below (Theorems **1.1–8.3**) is formally proved and kernel-verified in Lean 4 (with Theorem 7.4 explicitly conditioned on the published Laurent–Mignotte–Nesterenko 1995 bound for $k > 15600$), while [Monograph 8](docs/08-2adic-log-stabilization-omega-and-barriers.md) provides a rigorous diagnosis of the exact two remaining open barriers (arbitrary-$m$ cycle divisibility and zero-density divergent orbits).

---

## Research Narrative

The work progresses through eight tightly connected monographs that bridge the original 2020 lattice geometry directly to modern $2$-adic, $3$-adic, ergodic, and Diophantine Collatz theory:

1. **[Lattice Perspective (2020 Handwritten Notes)](docs/01-lattice-perspective.md):** Embeds integers on the lattice $g(x, -y) = 2^x(y + 1) - 1$, where the shortened odd step $(3t + 1)/2$ acts as a simple affine walk $(x, -y) \mapsto (x - 1, -(3y + 2))$ collapsing to $H(x, -y) = 3^x(y + 1) - 1$ in $2x$ standard steps. Contrasts this with the bijective $2$-adic odd-part matrix $M(r, c) = (2r + 1) \cdot 2^c$.
2. **[Binary Carry Algebra for $3x$](docs/02-binary-carry-algebra.md):** Formalizes the local binary expansion of contiguous `1`-blocks ($3G = \texttt{101}\cdots\texttt{101}_2$) and resolves inter-block carries into parallel bitwise operators (`partial_sum`, `first_order_carry`, `carry_collision`, `second_carry`).
3. **[Binary Structural Dynamics](docs/03-structural-dynamics.md):** Proves the Right-$k$ Countdown, Alternating Annihilation, the $\mathrm{rk}=1$ Division Law, the **Repunit Odd–Even Pairing Theorem** (exact coalescence of $2^k - 1$ and $2^{k+1} - 1$ at odd step $k + 1$ for every odd $k \ge 3$), the **Exact All-Singleton Preimage Characterization** of repunits, and the complete $2$-adic alternation law for isolated blocks under pure $3^s$ growth.
4. **[Unshifted Block Decomposition & Countdown Popcount](docs/04-decomposition-and-popcount.md):** Eliminates bit-shifting via $U_{n+1} = 3U_n + \mathrm{LSB}(U_n)$ to separate inert non-rightmost blocks ($G_i \cdot 3^t$) from the active rightmost block, proves exact collision timing, derives the exact countdown popcount $\omega(C^{(s)}(2^k - 1)) = \omega(3^s) + k - s - 1$, and pinpoints the irreducible $\omega(3^s)$ barrier ([OEIS A011754](https://oeis.org/A011754)).
5. **[Base-Agnostic Algebra, Binomial Waves & Density Laws](docs/05-base-agnostic-wave-model.md):** Strips away base-$2$ digits via boundary sums $\sum (2^{U_i} - 2^{L_i})$, connects $3^S = (2+1)^S$ to binary carry resolution over Pascal's triangle, constructs an implicit $2$-adic Diophantine trajectory encoding for $2^k - 1$, and proves exact window periodicity ($t = 2^{l-2}$ verified up to $l = 100$) and period-averaged bit densities (including the exact $\bmod 8$ invariant fixing bits $0$ and $2$).
6. **[Lattice Phase Ergodicity, Constructive Terras–Korec Density-One & Exact 3-Adic Tao Duality](docs/06-lattice-phase-ergodicity-and-tao-duality.md):** Introduces the **Lattice Phase Map** $P(t)$, proves exact $(2,3)$-adic valuation conservation $\nu_3(2^\ell P(t)+1) = \nu_2(t+1)+\nu_3(t+1)$, proves the exact parity bijection $\Phi_N$, derives pure-$\mathbb{N}$ constructive proofs of **Terras (1976)** and **Korec (1994, $\theta = 4/5 = 0.80$)** density-one theorems, and proves the **exact operator-algebraic half-shift duality** $\Psi \stackrel{d}{=} 2^{-1}\Gamma$ connecting $P(t)$ directly to **Terence Tao's (2019/2022)** $3$-adic Syracuse measure.
7. **[Dual Lattice $m$-Cycle Theory, Baker-Free Repunit Exclusions & Steiner 1-Cycle Bounds](docs/07-dual-lattice-cycles-and-steiner-bounds.md):** Derives the exact **Dual Lattice $m$-Cycle Equation** for arbitrary $m \ge 1$ (unifying the $\mathbb{Z}^+$ and $\mathbb{Z}^-$ cycles $1, -5, -17$ via $|y_0+1|=1$), proves unconditional Baker-free exclusions for multiples of $3$ and all repunit $1$- and $2$-cycles, constructs a pure-$\mathbb{N}$ two-convergent certificate ruling out **all Collatz 1-cycles for $2 \le k \le 15600$**, formalizes **Steiner's (1977) Global 1-Cycle Theorem** via LMN (1995), and analyzes the arbitrary-$m$ divisibility barrier.
8. **[2-Adic Logarithmic Stabilization, Elementary $\omega(3^s)$ Bounds, Divergent-Orbit Duality & The Open Frontier](docs/08-2adic-log-stabilization-omega-and-barriers.md):** Proves the exact post-decay quadratic recurrence $X_{a+1} = X_a + 2^{a+1} X_a^2$ stabilizing $2$-adically onto $\frac{u}{4}\log_2(3)$ (with a Mod-16 lock forcing $\tau_2 = 3$ for all $a \ge 3$), formalizes **Gersonides's (1343) Theorem** to prove $\omega(3^s) \ge 3$ ($s \ge 3$) and $\omega(3^s) \ge 4$ (odd $s \ge 3$), proves the **Dual $3\Delta - 1$ Recurrence & Strict $\Delta_N > 1$ Barrier Theorem** for divergent orbits via Theorem 1.3(3), and maps the exact open frontier.

---

## Theorem Index

Every theorem below has a complete mathematical proof in `docs/`, an automated computational test in [`tests/test_theorems.py`](tests/test_theorems.py), and a **zero-`sorry`, zero-custom-axiom Lean 4 formalization** audited in [`lean/CollatzResearch/AxiomAudit.lean`](lean/CollatzResearch/AxiomAudit.lean).

| ID | Theorem | Monograph | Lean 4 Verification |
|---|---|---|---|
| **1.1** | Lattice Coverage & Canonical Representation ($g(x, -y) = 2^x(y+1) - 1$) | [`01-lattice-perspective.md`](docs/01-lattice-perspective.md) | [`Doc01Lattice.lean`](lean/CollatzResearch/Doc01Lattice.lean) |
| **1.2** | Lattice Step Law ($T(g(x, -y)) = g(x - 1, -(3y + 2))$) | [`01-lattice-perspective.md`](docs/01-lattice-perspective.md) | [`Doc01Lattice.lean`](lean/CollatzResearch/Doc01Lattice.lean) |
| **1.3** | Iterated Lattice Collapse ($H(x, -y) = 3^x(y + 1) - 1$ in $2x$ steps) | [`01-lattice-perspective.md`](docs/01-lattice-perspective.md) | [`Doc01Lattice.lean`](lean/CollatzResearch/Doc01Lattice.lean) |
| **2.1–2.3** | Isolated $3G$ Expansion, First-Order Carry & Second-Order Collision | [`02-binary-carry-algebra.md`](docs/02-binary-carry-algebra.md) | [`Doc02BinaryAlgebra.lean`](lean/CollatzResearch/Doc02BinaryAlgebra.lean) |
| **3.1** | Right-$k$ Countdown ($\mathrm{rk}(x) = k \ge 2 \Rightarrow \nu_2 = 1,\; \mathrm{rk}(C(x)) = k - 1$) | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) | [`Doc03StructuralDynamics.lean`](lean/CollatzResearch/Doc03StructuralDynamics.lean) |
| **3.2–3.4** | Alternating Annihilation, $\mathrm{rk}=1$ Division Law & Repunit First Step | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) | [`Doc03StructuralDynamics.lean`](lean/CollatzResearch/Doc03StructuralDynamics.lean) |
| **3.5** | Equivalence of Collatz to Repunit Reachability & Strict Descent | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) | [`Doc03StructuralDynamics.lean`](lean/CollatzResearch/Doc03StructuralDynamics.lean) |
| **3.6** | Repunit Odd–Even Pairing ($C^{(k+1)}(2^k-1) = C^{(k+1)}(2^{k+1}-1)$ for odd $k \ge 3$) | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) | [`Doc03StructuralDynamics.lean`](lean/CollatzResearch/Doc03StructuralDynamics.lean) |
| **3.7** | Exact All-Singleton Preimage Characterization of Repunits | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) | [`Doc03StructuralDynamics.lean`](lean/CollatzResearch/Doc03StructuralDynamics.lean) |
| **3.8** | Complete $2$-Adic Alternation of $\mathrm{rk}(3^s(2^k - 1))$ via LTE | [`03-structural-dynamics.md`](docs/03-structural-dynamics.md) | [`Doc03StructuralDynamics.lean`](lean/CollatzResearch/Doc03StructuralDynamics.lean) |
| **4.1–4.2** | Unshifted Collatz Recurrence & Multi-Block Additive Decomposition | [`04-decomposition-and-popcount.md`](docs/04-decomposition-and-popcount.md) | [`Doc04Decomposition.lean`](lean/CollatzResearch/Doc04Decomposition.lean) |
| **4.3–4.4** | Isolated Trailing-Zero Countdown & Inter-Block Collision Timing Law | [`04-decomposition-and-popcount.md`](docs/04-decomposition-and-popcount.md) | [`Doc04Decomposition.lean`](lean/CollatzResearch/Doc04Decomposition.lean) |
| **4.5** | Exact Countdown Popcount ($\omega(C^{(s)}(2^k-1)) = \omega(3^s) + k - s - 1$) | [`04-decomposition-and-popcount.md`](docs/04-decomposition-and-popcount.md) | [`Doc04Decomposition.lean`](lean/CollatzResearch/Doc04Decomposition.lean) |
| **5.1–5.2** | Repunit Decay ($2k$ steps to $3^k - 1$) & Implicit $2$-Adic Diophantine Encoding | [`05-base-agnostic-wave-model.md`](docs/05-base-agnostic-wave-model.md) | [`Doc05WaveModel.lean`](lean/CollatzResearch/Doc05WaveModel.lean) |
| **5.3** | Isolated Window Period ($2^{l-2}$) & Exact $\bmod 8$ Density ($\rho(l) = \frac{1}{2} + \frac{1}{l}$) | [`05-base-agnostic-wave-model.md`](docs/05-base-agnostic-wave-model.md) | [`Doc05WaveModel.lean`](lean/CollatzResearch/Doc05WaveModel.lean) |
| **5.4** | Linear Carry Superposition & Continuous $\mathrm{rk}$ Carry Annihilation | [`05-base-agnostic-wave-model.md`](docs/05-base-agnostic-wave-model.md) | [`Doc05WaveModel.lean`](lean/CollatzResearch/Doc05WaveModel.lean) |
| **6.1** | Lattice Phase Map $P(t)$, Affine Law & $(2,3)$-Adic Valuation Conservation | [`06-lattice-phase-ergodicity-and-tao-duality.md`](docs/06-lattice-phase-ergodicity-and-tao-duality.md) | [`Doc06LatticePhaseErgodicity.lean`](lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean) |
| **6.2** | Exact Parity Vector Bijection $\Phi_N : \mathbb{Z}/2^N\mathbb{Z} \xrightarrow{\sim} \{0,1\}^N$ | [`06-lattice-phase-ergodicity-and-tao-duality.md`](docs/06-lattice-phase-ergodicity-and-tao-duality.md) | [`Doc06LatticePhaseErgodicity.lean`](lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean) |
| **6.3–6.5** | Pure-$\mathbb{N}$ Markov Decay, Terras (1976) & Korec (1994, $\theta = 4/5$) Density-One | [`06-lattice-phase-ergodicity-and-tao-duality.md`](docs/06-lattice-phase-ergodicity-and-tao-duality.md) | [`Doc06LatticePhaseErgodicity.lean`](lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean) |
| **6.6** | Operator-Algebraic Half-Shift Duality ($\Psi \stackrel{d}{=} 2^{-1}\Gamma$, Tao $3$-Adic Bridge) | [`06-lattice-phase-ergodicity-and-tao-duality.md`](docs/06-lattice-phase-ergodicity-and-tao-duality.md) | [`Doc06LatticePhaseErgodicity.lean`](lean/CollatzResearch/Doc06LatticePhaseErgodicity.lean) |
| **7.1** | Exact Dual Lattice $m$-Cycle Equation (Arbitrary $m \ge 1$; $\mathbb{Z}^+ / \mathbb{Z}^-$ Symmetry) | [`07-dual-lattice-cycles-and-steiner-bounds.md`](docs/07-dual-lattice-cycles-and-steiner-bounds.md) | [`Doc07DualLatticeCycles.lean`](lean/CollatzResearch/Doc07DualLatticeCycles.lean) |
| **7.2** | Baker-Free Cycle Exclusions (Multiples of $3$; Repunit 1- & 2-Cycles) | [`07-dual-lattice-cycles-and-steiner-bounds.md`](docs/07-dual-lattice-cycles-and-steiner-bounds.md) | [`Doc07DualLatticeCycles.lean`](lean/CollatzResearch/Doc07DualLatticeCycles.lean) |
| **7.3–7.4** | Convergent-Determinant 1-Cycle Exclusion ($2 \le k \le 15600$) & Steiner (1977) Global 1-Cycle Theorem | [`07-dual-lattice-cycles-and-steiner-bounds.md`](docs/07-dual-lattice-cycles-and-steiner-bounds.md) | [`Doc07DualLatticeCycles.lean`](lean/CollatzResearch/Doc07DualLatticeCycles.lean) |
| **7.5** | Exact Lattice $m$-Cycle Phase Height Bounds | [`07-dual-lattice-cycles-and-steiner-bounds.md`](docs/07-dual-lattice-cycles-and-steiner-bounds.md) | [`Doc07DualLatticeCycles.lean`](lean/CollatzResearch/Doc07DualLatticeCycles.lean) |
| **8.1** | Post-Decay Quadratic Recurrence $X_{a+1} = X_a + 2^{a+1}X_a^2 \to \frac{u}{4}\log_2(3)$ & Mod-16 Lock | [`08-2adic-log-stabilization-omega-and-barriers.md`](docs/08-2adic-log-stabilization-omega-and-barriers.md) | [`Doc08TwoAdicStabilizationAndBarriers.lean`](lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean) |
| **8.2** | Gersonides (1343) & Elementary $\omega(3^s)$ Lower Bounds ($\ge 3$ for $s \ge 3$, $\ge 4$ for odd $s \ge 3$) | [`08-2adic-log-stabilization-omega-and-barriers.md`](docs/08-2adic-log-stabilization-omega-and-barriers.md) | [`Doc08TwoAdicStabilizationAndBarriers.lean`](lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean) |
| **8.3** | Divergent-Orbit Dual $3\Delta - 1$ Recurrence, Strict $\Delta_N > 1$ Barrier & Peak Amplification | [`08-2adic-log-stabilization-omega-and-barriers.md`](docs/08-2adic-log-stabilization-omega-and-barriers.md) | [`Doc08TwoAdicStabilizationAndBarriers.lean`](lean/CollatzResearch/Doc08TwoAdicStabilizationAndBarriers.lean) |

---

## Repository Structure

```text
.
├── docs/
│   ├── 01-lattice-perspective.md                      # Formalized 2020 handwritten notes + digitized grid
│   ├── 02-binary-carry-algebra.md                     # 3x block expansion & bitwise carry synthesis
│   ├── 03-structural-dynamics.md                      # Core odd-map, repunit, and rk theorems
│   ├── 04-decomposition-and-popcount.md               # Unshifted decomposition, collisions, ω(3^s) barrier
│   ├── 05-base-agnostic-wave-model.md                 # Binomial waves, Diophantine encoding & density laws
│   ├── 06-lattice-phase-ergodicity-and-tao-duality.md # Lattice Phase Map, Terras/Korec & Tao 3-adic duality
│   ├── 07-dual-lattice-cycles-and-steiner-bounds.md   # Dual m-cycles, repunit exclusions & Steiner 1-cycles
│   ├── 08-2adic-log-stabilization-omega-and-barriers.md # 2-adic log_2(3), Gersonides, Δ_N > 1 & open frontier
│   └── scans/                                         # Original 2020 handwritten PDF scans (archival)
├── lean/                                              # Pure Lean 4 formalization (zero sorry, zero custom axioms)
│   ├── lean-toolchain
│   ├── lakefile.toml
│   ├── CollatzResearch.lean
│   └── CollatzResearch/
│       ├── Basic.lean                                 # Core Collatz maps, v2/v3, LTE, popcount, rk
│       ├── Doc01Lattice.lean                          # Theorems 1.1–1.3
│       ├── Doc02BinaryAlgebra.lean                    # Theorems 2.1–2.3
│       ├── Doc03StructuralDynamics.lean               # Theorems 3.1–3.8
│       ├── Doc04Decomposition.lean                    # Theorems 4.1–4.5
│       ├── Doc05WaveModel.lean                        # Theorems 5.1–5.4
│       ├── Doc06LatticePhaseErgodicity.lean           # Theorems 6.1–6.6
│       ├── Doc07DualLatticeCycles.lean                # Theorems 7.1–7.5
│       ├── Doc08TwoAdicStabilizationAndBarriers.lean  # Theorems 8.1–8.3
│       └── AxiomAudit.lean                            # #print axioms audit across all 46 major theorems
├── src/collatz_research/                              # Zero-dependency Python >=3.10 research library & CLI
│   ├── core.py
│   ├── lattice.py
│   ├── binary_algebra.py
│   ├── decomposition.py
│   ├── waves.py
│   ├── phase_dynamics.py                              # Phase map, exact Fraction Tao duality, cycles, log_2(3)
│   └── cli.py
├── experiments/
│   ├── structural_study.py                            # Empirical studies for Monographs 1–5
│   ├── frontier_study.py                              # Reproducible studies for Monographs 6–8
│   └── visualize_binomial.py                          # Terminal visualizer for (2 + 1)^S Pascal expansion
├── tests/
│   └── test_theorems.py                               # Automated verification suite (32 tests, Docs 01–08)
├── visualizer/
│   └── index.html                                     # Interactive dual-grid HTML5 visualizer (no server needed)
├── CITATION.cff
├── LICENSE                                            # MIT (code & Lean formalization)
├── LICENSE-DOCS                                       # CC BY 4.0 (research notes & scans)
└── pyproject.toml
```

---

## Quick Start

### 1. Verify ALL Theorems (1.1–8.3) in Lean 4

Requires only **Lean 4** (managed automatically via `elan` and `lean/lean-toolchain`; zero Mathlib download required — builds cleanly from scratch in seconds):

```bash
cd lean
lake build
lake env lean CollatzResearch/AxiomAudit.lean
```

Every audited theorem prints ONLY Lean's core logic (`propext`, `Classical.choice`, `Quot.sound`, or zero axioms) with **zero `sorryAx`**, **zero `Lean.ofReduceBool`**, and **zero custom axioms**.

### 2. Run the Python Theorem Verification Suite

Requires only **Python 3.10+** (zero third-party dependencies):

```bash
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

### 3. Explore via the CLI

```bash
# Monographs 1–5
PYTHONPATH=src python3 -m collatz_research.cli lattice 27
PYTHONPATH=src python3 -m collatz_research.cli trace 31
PYTHONPATH=src python3 -m collatz_research.cli 3x 14205
PYTHONPATH=src python3 -m collatz_research.cli repunit 13 --phases
PYTHONPATH=src python3 -m collatz_research.cli window 130 100
PYTHONPATH=src python3 -m collatz_research.cli binom 5
PYTHONPATH=src python3 -m collatz_research.cli decomp 91 5

# Monographs 6–8
PYTHONPATH=src python3 -m collatz_research.cli phase 27
PYTHONPATH=src python3 -m collatz_research.cli tao-duality 2
PYTHONPATH=src python3 -m collatz_research.cli cycle 4,1 3,3
PYTHONPATH=src python3 -m collatz_research.cli log3 1 --bits 64
PYTHONPATH=src python3 -m collatz_research.cli steiner
```

### 4. Run Reproducible Empirical Studies & Binomial Visualizer

```bash
PYTHONPATH=src python3 experiments/structural_study.py all
PYTHONPATH=src python3 experiments/frontier_study.py all
PYTHONPATH=src python3 experiments/visualize_binomial.py 5 --mode upshift
```

### 5. Open the Interactive Dual-Grid Visualizer

Open [`visualizer/index.html`](visualizer/index.html) directly in any modern browser to interactively explore:
- **2020 Handwritten Lattice** $g(x, -y) = 2^x(y + 1) - 1$ (showing duplicate occurrences, step jumps $\Delta y = 2(y+1)$, and diagonal countdown walks to $H(x, -y) = 3^x(y + 1) - 1$), and
- **2-Adic Odd-Part Matrix** $M(r, c) = (2r + 1) \cdot 2^c$ (highlighting full Collatz trajectories across odd rows and powers of $2$).

---

## License

- **Code & Lean 4 Formalization** (`src/`, `lean/`, `experiments/`, `tests/`, `visualizer/`): [MIT License](LICENSE)
- **Research Documentation & Handwritten Scans** (`docs/`): [CC BY 4.0](LICENSE-DOCS)
