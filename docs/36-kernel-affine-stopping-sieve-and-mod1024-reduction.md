# Monograph 36: Pure-Kernel Constructive Affine Stopping-Time Sieve Engine, Mod-1024 Strong-Induction Reduction (93.75% Eliminated) & Mod-3072 Cycle/Tail-Minimum Sieve (95.83% Eliminated)

> **Status:** 100% Unconditional, Machine-Verified in Pure Zero-Mathlib Lean 4 ([`Doc36KernelAffineStoppingSieveAndMod1024Reduction.lean`](../lean/CollatzResearch/Doc36KernelAffineStoppingSieveAndMod1024Reduction.lean), 392 lines, 4 kernel-audited theorems, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO LMN, ZERO Barina).

---

## Executive Summary

Monograph 36 builds a **universal pure-kernel constructive affine stopping-time sieve engine** (`affineDrops D r`) with divide-and-conquer binary-tree kernel verification (`countPow2` / `allPow2`), pushing [Monograph 35](35-constructive-closure-and-kraft-stopping-tree.md)'s constructive strong-induction frontier from depth 5 ($\bmod 32$, 87.5%) to **depth 8 ($\bmod 256$, 92.58%)** and **depth 10 ($\bmod 1024$, 93.75%)**, and intersecting with mod-3 dead-leaf exclusion to eliminate **95.83%** of all residue classes modulo 3072:

1. **Universal Soundness & Depth-$D$ Constructive Reduction (Theorem 36.1):** Proves that for EVERY depth $D$, residue $r$, and quotient $q \ge 1$, `affineDrops D r = true` guarantees an explicit stopping time $1 \le L \le D$ with $T^L(2^D q + r) < 2^D q + r$, and proves via pure strong induction (zero contradiction) that verifying the base $1 \le x < 2^D$ plus finite stopping times on the surviving classes `affineDrops D (x % 2^D) = false` implies `∀ x ≥ 1, ReachesOne x`.
2. **Kernel-Verified Mod-256 (92.58%) & Mod-1024 (93.75%) Constructive Sieves (Theorem 36.2):** Verified 100% inside Lean 4's pure kernel via `countPow2`:
   - **Depth 8 ($\bmod 256$):** **237 of 256 (92.58%)** residue classes drop constructively in $\le 8$ steps (only **19/256 = 7.42%** survive).
   - **Depth 10 ($\bmod 1024$):** **960 of 1024 (93.75%)** residue classes drop constructively in $\le 10$ steps (only **64/1024 = 6.25%** survive).
3. **Combined Mod-768 (95.05%) & Mod-3072 (95.83%) Cycle & Tail-Minimum Sieves (Theorem 36.3):** Combining `affineDrops` with dead-leaf exclusion ($3 \nmid y$) restricts every tail-minimum with an odd predecessor and every non-trivial cycle global minimum to:
   - **38 of 768 (4.95%)** residue classes modulo 768 (**95.05% eliminated!**),
   - **128 of 3072 (4.17%)** residue classes modulo 3072 (**95.83% eliminated!**).
4. **Complete Pure-Kernel Base $1 \le x < 1024$ & Full Mod-1024 Strong-Induction Reduction (Theorem 36.4):** Verifies `∀ x, 1 ≤ x → x < 1024 → ReachesOne x` inside Lean 4's pure kernel via `allPow2` (`max 113 steps ≤ 120`), proving constructively that the **ENTIRE Collatz Conjecture** reduces to showing finite stopping time solely on the **64 surviving classes modulo 1024 (6.25% of $\mathbb{N}$)**.

---

## Constructive Sieve Progression (Kernel-Verified)

| Modulus | Depth $D$ | Constructively Eliminated | Surviving Classes | Dead-Leaf Combined ($3 \nmid y$) |
| :---: | :---: | :---: | :---: | :---: |
| $32$ | $5$ | $28 / 32$ ($87.50\%$) | $4 / 32$ ($12.50\%$) | $8 / 96$ ($8.33\%$) |
| $256$ | $8$ | $237 / 256$ ($92.58\%$) | $19 / 256$ ($7.42\%$) | $38 / 768$ ($4.95\%$) |
| **$1024$** | **$10$** | **$960 / 1024$ ($93.75\%$)** | **$64 / 1024$ ($6.25\%$)** | **$128 / 3072$ ($4.17\%$)** |

---

## Verification & Reproducibility

- **Lean 4 Kernel Audit:** `cd lean && lake build CollatzResearch.Doc36KernelAffineStoppingSieveAndMod1024Reduction CollatzResearch.AxiomAudit` (123/123 jobs, 0 errors, 0 warnings on Doc 36, 282 audited theorems, `CLEAN_AXIOMS`).
- **Python CLI:** `PYTHONPATH=src python3 -m collatz_research.cli mod1024-sieve`
- **Frontier Study 33:** `PYTHONPATH=src python3 experiments/frontier_study.py mod1024-sieve`
- **Unit Test Suite:** `PYTHONPATH=src python3 -m unittest discover -s tests -p "test_*.py" -v` (68/68 tests passing).
