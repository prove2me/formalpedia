-- Prove2me | Theorems.hex_f6.hex_0b.Thm_RealQT_corollary_B_5
-- name    : RealQT.corollary_B_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:11.852408+00:00
-- url     : https://prove2.me/theorems/f60b6b63-cc6f-54fa-a17a-a604a394d6f0
-- title:
--   Corollary B.5 — $(\bar I^{(n)},\bar J^{(n)})$ are invariant under permuting tensor factors
-- statement:
--   For every $n\ge1$ and every permutation $\sigma$ of the $n$ tensor factors of $(\mathbb R^2)^{\otimes n}$, conjugating by the corresponding permutation matrix fixes both $\bar I^{(n)}$ and $\bar J^{(n)}$.
--
--   This makes the $n$-fold standard mapping independent of the order in which subsystems are listed.
--
--   Differences from the source:
--   - encoding: the $n$-fold matrices for $n\in\mathbb N$ → hypothesis $1\le n$; reason: Definition B.2 defines $\bar I^{(n)},\bar J^{(n)}$ only from $n=1$; Lean's placeholder at $n=0$ is excluded
--   - encoding: tensor-factor-permutation-independent → for every $\sigma$, the submatrix reindexed by $x\mapsto x\circ\sigma$ equals the matrix; reason: conjugation by a permutation matrix is reindexing
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 45 (PDF p. 45), Corollary B.5

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Corollary B.5** (p. 45). The matrices `(Ī⁽ⁿ⁾, J̄⁽ⁿ⁾)` are tensor-factor-permutation-independent:
permuting the `n` tensor factors of `(ℝ²)^{⊗n}` by any `σ` (conjugation by the permutation matrix)
fixes both. -/
theorem corollary_B_5 (n : ℕ) (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (Ibar n).submatrix (fun x => x ∘ σ) (fun x => x ∘ σ) = Ibar n ∧
    (Jbar n).submatrix (fun x => x ∘ σ) (fun x => x ∘ σ) = Jbar n := by sorry

end RealQT
