-- Prove2me | Theorems.hex_e2.hex_1d.Thm_FD1D_V5_Dynamics_stateRemainder_nonneg
-- name    : FD1D.V5.Dynamics.stateRemainder_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:26.262433+00:00
-- url     : https://prove2.me/theorems/e21df01e-22c9-48ce-b5c6-8adbd6a15bb7
-- title:
--   Dynamics: state Remainder nonneg
-- statement:
--   The Dynamics construction uses the state Remainder nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L423-L436
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L423-L436

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_98.hex_9f.Thm_FD1D_HierarchicalDynamics_stateRemainder_nonneg

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.stateRemainder_nonneg
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    0 ≤ stateRemainder a x := by sorry
