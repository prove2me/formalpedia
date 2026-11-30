-- Prove2me | Theorems.hex_ee.hex_26.Thm_FD1D_SupplyConfiguration_selectedSupplyPoint_measurable
-- name    : FD1D.SupplyConfiguration.selectedSupplyPoint_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:14:42.798798+00:00
-- url     : https://prove2.me/theorems/ee26f93e-7461-5402-80b8-1fb7ecc45386
-- title:
--   Supply Configuration: selected Supply Point measurable
-- statement:
--   The Supply Configuration construction uses the selected Supply Point measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Spatial.lean#L481-L487
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Spatial.lean#L481-L487

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Set MeasureTheory
open FD1D.SupplyConfiguration
variable {L m : ℕ}

theorem FD1D.SupplyConfiguration.selectedSupplyPoint_measurable (C : SupplyConfiguration L m)
    (q : DyadicMass L) (fallback : Fin m) :
    Measurable (C.selectedSupplyPoint q fallback) := by sorry
