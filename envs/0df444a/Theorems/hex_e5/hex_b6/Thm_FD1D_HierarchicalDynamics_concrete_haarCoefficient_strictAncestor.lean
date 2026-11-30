-- Prove2me | Theorems.hex_e5.hex_b6.Thm_FD1D_HierarchicalDynamics_concrete_haarCoefficient_strictAncestor
-- name    : FD1D.HierarchicalDynamics.concrete_haarCoefficient_strictAncestor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:23.053248+00:00
-- url     : https://prove2.me/theorems/e5b66762-a9a8-4663-ac18-525dcee2dce2
-- title:
--   Hierarchical Dynamics: concrete haar Coefficient strict Ancestor
-- statement:
--   A child swap at `i` fixes every concrete Haar coefficient at a strictly
--   shallower depth.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L141-L151
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L141-L151

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics

theorem FD1D.HierarchicalDynamics.concrete_haarCoefficient_strictAncestor
    {L m : ℕ} (a : ℝ) (ha : 0 < a)
    (i j : CompleteHaarNode L) (hji : j.1.val < i.1.val)
    (x : InventoryState (DyadicNode L) m) :
    (stateDyadicMass a
        (TreeSymmetry.inventorySwap i.1.isLt i.2 x)).nodeCoefficient j =
      (stateDyadicMass a x).nodeCoefficient j := by sorry
