-- Prove2me | Theorems.hex_fb.hex_66.Thm_FD1D_V5_Dynamics_deletionMarginal_eq
-- name    : FD1D.V5.Dynamics.deletionMarginal_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:21.289266+00:00
-- url     : https://prove2.me/theorems/fb66fb39-eb7e-4ed8-b5d7-cc4699290e30
-- title:
--   Dynamics: deletion Marginal eq
-- statement:
--   The Dynamics construction uses the deletion Marginal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L107-L118
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L107-L118

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_2c.hex_18.Thm_FD1D_HierarchicalDynamics_deletionMarginal_eq

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.deletionMarginal_eq
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    deletionMarginal a ha hm x hdL v =
      TreePolicy.deletionMass (aggregatedInventory x) a d v := by sorry
