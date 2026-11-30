-- Prove2me | Theorems.hex_ef.hex_9c.Thm_FD1D_V5_TreeSymmetry_kernel_equivariant_subtreeSwap
-- name    : FD1D.V5.TreeSymmetry.kernel_equivariant_subtreeSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:01:56.229242+00:00
-- url     : https://prove2.me/theorems/ef9c155b-c489-4cf4-a0bc-98ed2785a991
-- title:
--   Tree Symmetry: kernel equivariant subtree Swap
-- statement:
--   The Tree Symmetry construction uses the kernel equivariant subtree Swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L422-L431
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L422-L431

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.kernel_equivariant_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (Dynamics.kernel
        (L := (d + 1) + n) (m := m) a ha hm).Equivariant
      (inventoryPerm (subtreeSwap v n)) := by sorry
