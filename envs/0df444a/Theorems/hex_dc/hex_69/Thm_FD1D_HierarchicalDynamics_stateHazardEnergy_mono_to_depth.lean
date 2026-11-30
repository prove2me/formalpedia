-- Prove2me | Theorems.hex_dc.hex_69.Thm_FD1D_HierarchicalDynamics_stateHazardEnergy_mono_to_depth
-- name    : FD1D.HierarchicalDynamics.stateHazardEnergy_mono_to_depth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:24:15.466117+00:00
-- url     : https://prove2.me/theorems/dc69bd82-57c0-44cc-8e55-574d743bfca1
-- title:
--   Hierarchical Dynamics: state Hazard Energy mono to depth
-- statement:
--   The Hierarchical Dynamics construction uses the state Hazard Energy mono to depth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L853-L862
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L853-L862

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.stateHazardEnergy_mono_to_depth
    (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m)
    {i j : ℕ} (hij : i ≤ j) (hjL : j ≤ L) :
    stateHazardEnergy a x i ≤ stateHazardEnergy a x j := by sorry
