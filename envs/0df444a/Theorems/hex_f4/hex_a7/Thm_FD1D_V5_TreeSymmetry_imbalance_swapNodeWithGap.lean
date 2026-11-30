-- Prove2me | Theorems.hex_f4.hex_a7.Thm_FD1D_V5_TreeSymmetry_imbalance_swapNodeWithGap
-- name    : FD1D.V5.TreeSymmetry.imbalance_swapNodeWithGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:59:12.445375+00:00
-- url     : https://prove2.me/theorems/f4a78495-e950-51cd-bf03-4358d57854f6
-- title:
--   Tree Symmetry: imbalance swap Node With Gap
-- statement:
--   The Tree Symmetry construction uses the imbalance swap Node With Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L349-L358
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L349-L358

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.imbalance_swapNodeWithGap
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (x : InventoryState (DyadicNode L) m) (a : ℝ) :
    TreePolicy.imbalance
        (Dynamics.aggregatedInventory
          (inventorySwapWithGap v r hlevel x)) a d v =
      -TreePolicy.imbalance (Dynamics.aggregatedInventory x) a d v := by sorry
