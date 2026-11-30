-- Prove2me | Theorems.hex_e6.hex_f2.Thm_FD1D_V5_Dynamics_aggregatedInventory_count
-- name    : FD1D.V5.Dynamics.aggregatedInventory_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:05:35.18825+00:00
-- url     : https://prove2.me/theorems/e6f22218-327c-4725-af69-3f62b23f3598
-- title:
--   Dynamics: aggregated Inventory count
-- statement:
--   The Dynamics construction uses the aggregated Inventory count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L30-L35
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L30-L35

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_6b.hex_e1.Thm_FD1D_HierarchicalDynamics_aggregatedInventory_count

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.aggregatedInventory_count
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    (aggregatedInventory x).count d v =
      ∑ w ∈ leafBlock hdL v, x.1 w := by sorry
