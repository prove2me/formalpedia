-- Prove2me | Theorems.hex_f7.hex_cc.Thm_FD1D_V5_Transport_stateDyadicMass_leafMass_eq_deletionRule
-- name    : FD1D.V5.Transport.stateDyadicMass_leafMass_eq_deletionRule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:09:30.525053+00:00
-- url     : https://prove2.me/theorems/f7cc027a-e4aa-4610-9957-b144ad7ae2df
-- title:
--   Transport: state Dyadic Mass leaf Mass eq deletion Rule
-- statement:
--   The Transport construction uses the state Dyadic Mass leaf Mass eq deletion Rule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L219-L230
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L219-L230

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_a3.hex_15.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_leafMass_eq_deletionRule

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}

theorem FD1D.V5.Transport.stateDyadicMass_leafMass_eq_deletionRule
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    (stateDyadicMass a x).leafMass w =
      (Dynamics.deletionRule a ha hm).prob x w := by sorry
