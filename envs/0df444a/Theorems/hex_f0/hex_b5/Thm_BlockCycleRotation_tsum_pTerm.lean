-- Prove2me | Theorems.hex_f0.hex_b5.Thm_BlockCycleRotation_tsum_pTerm
-- name    : BlockCycleRotation.tsum_pTerm
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-09-05T10:00:10.120529+00:00
-- url     : https://prove2.me/theorems/f0b5df60-e92a-42d4-92d8-3374372018f0
-- title:
--   `∑ pTerm = ζ(2,1)`
-- statement:
--   **`∑ pTerm = ζ(2,1)`**: the reindexing `(i,j) ↦ (a,a') = (i+j+2, i+1)`.
--
--   This is an auxiliary lemma of the formalization rather than a result stated in the paper.
-- source:
--   Valentin Blomer and Kai-Uwe Bux, "The cost of cyclic permutations and remainder sums in the Euclidean algorithm", AofA 2026, LIPIcs vol. 381, pp. 14:1-14:17, doi:10.4230/LIPIcs.AofA.2026.14. Numbering follows the full version, arXiv:2601.00979v1. Lean source: https://github.com/dbenbenn/block-cycle-rotation/blob/f69003fd8b00c9b5d6d1a4f6807b4943bce0a92c/BlockCycleRotation/Remark21.lean#L512-L539

import Definitions.hex_8b.hex_dd.Def_BlockCycleRotation_Remark21
import Mathlib

open BlockCycleRotation
open Real Finset Filter Topology

theorem BlockCycleRotation.tsum_pTerm : ∑' p : ℕ × ℕ, zTerm p = ∑' q : ℕ × ℕ, pTerm q := by sorry
