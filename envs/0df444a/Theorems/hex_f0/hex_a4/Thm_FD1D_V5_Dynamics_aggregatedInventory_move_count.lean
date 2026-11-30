-- Prove2me | Theorems.hex_f0.hex_a4.Thm_FD1D_V5_Dynamics_aggregatedInventory_move_count
-- name    : FD1D.V5.Dynamics.aggregatedInventory_move_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:28:48.575385+00:00
-- url     : https://prove2.me/theorems/f0a4da5f-92fd-5903-ad4f-110db7ea44bf
-- title:
--   Dynamics: aggregated Inventory move count
-- statement:
--   The Dynamics construction uses the aggregated Inventory move count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L120-L132
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L120-L132

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_ca.hex_f4.Thm_FD1D_HierarchicalDynamics_aggregatedInventory_move_count

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.aggregatedInventory_move_count
    (x : InventoryState (DyadicNode L) m)
    {deleted arrived : DyadicNode L} (hdeleted : 0 < x.1 deleted)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    (aggregatedInventory
        (InventoryState.move x deleted arrived)).count d v =
      updateCount ((aggregatedInventory x).count d v)
        (FD1D.HierarchicalDynamics.inBlock
          (leafBlock hdL v) deleted)
        (FD1D.HierarchicalDynamics.inBlock
          (leafBlock hdL v) arrived) := by sorry
