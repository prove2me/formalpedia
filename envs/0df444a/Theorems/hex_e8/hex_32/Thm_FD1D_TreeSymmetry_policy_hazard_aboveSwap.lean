-- Prove2me | Theorems.hex_e8.hex_32.Thm_FD1D_TreeSymmetry_policy_hazard_aboveSwap
-- name    : FD1D.TreeSymmetry.policy_hazard_aboveSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:23.102612+00:00
-- url     : https://prove2.me/theorems/e832bd61-147d-4667-8799-33f50276f6ee
-- title:
--   Tree Symmetry: policy hazard above Swap
-- statement:
--   Hazards at every level weakly above the swapped node are unchanged.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L554-L595
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L554-L595

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.policy_hazard_aboveSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {k : ℕ} (hkd : k ≤ d) (w : DyadicNode k) :
    HierarchicalPolicy.hazard
        (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a k w =
      HierarchicalPolicy.hazard (stateAggregate x) a k w := by sorry
