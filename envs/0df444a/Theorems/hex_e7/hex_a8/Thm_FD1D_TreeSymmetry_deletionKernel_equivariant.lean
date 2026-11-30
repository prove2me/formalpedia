-- Prove2me | Theorems.hex_e7.hex_a8.Thm_FD1D_TreeSymmetry_deletionKernel_equivariant
-- name    : FD1D.TreeSymmetry.deletionKernel_equivariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:16.67698+00:00
-- url     : https://prove2.me/theorems/e7a8ef5f-3d6d-42ee-b4fa-c6851557c1f7
-- title:
--   Tree Symmetry: deletion Kernel equivariant
-- statement:
--   The Tree Symmetry construction uses the deletion Kernel equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L971-L996
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L971-L996

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.deletionKernel_equivariant
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ}
    (R : DeletionRule ι m) (e : Equiv.Perm ι)
    (hprob : ∀ x i, R.prob (inventoryPerm e x) (e i) = R.prob x i) :
    R.kernel.Equivariant (inventoryPerm e) := by sorry
