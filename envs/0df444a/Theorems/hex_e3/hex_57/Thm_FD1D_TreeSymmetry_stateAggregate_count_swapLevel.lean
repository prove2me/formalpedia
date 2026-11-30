-- Prove2me | Theorems.hex_e3.hex_57.Thm_FD1D_TreeSymmetry_stateAggregate_count_swapLevel
-- name    : FD1D.TreeSymmetry.stateAggregate_count_swapLevel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:20.143324+00:00
-- url     : https://prove2.me/theorems/e35728ed-9b7d-599b-98ff-714656edb260
-- title:
--   Tree Symmetry: state Aggregate count swap Level
-- statement:
--   Counts at the level of the swapped node itself are unchanged.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L333-L392
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L333-L392

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.stateAggregate_count_swapLevel
    {d n m : ℕ} (v w : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m) :
    (stateAggregate (inventoryPerm (subtreeSwap v n) x)).count d w =
      (stateAggregate x).count d w := by sorry
