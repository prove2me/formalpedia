-- Prove2me | Theorems.hex_e9.hex_a9.Thm_FD1D_TreeSymmetry_concrete_imbalance_swapNode
-- name    : FD1D.TreeSymmetry.concrete_imbalance_swapNode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:35.524648+00:00
-- url     : https://prove2.me/theorems/e9a94a01-ddb2-43bc-a4a3-19681b3be71e
-- title:
--   Tree Symmetry: concrete imbalance swap Node
-- statement:
--   The Tree Symmetry construction uses the concrete imbalance swap Node property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1026-L1035
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1026-L1035

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.concrete_imbalance_swapNode
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (x : InventoryState (DyadicNode L) m) (a : ℝ) :
    HierarchicalPolicy.imbalance
        (HierarchicalDynamics.aggregatedInventory
          (inventorySwap hdL v x)) a d v =
      -HierarchicalPolicy.imbalance
        (HierarchicalDynamics.aggregatedInventory x) a d v := by sorry
