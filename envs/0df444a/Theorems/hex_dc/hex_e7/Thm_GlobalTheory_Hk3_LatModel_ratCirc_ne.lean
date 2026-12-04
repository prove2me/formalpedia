-- Prove2me | Theorems.hex_dc.hex_e7.Thm_GlobalTheory_Hk3_LatModel_ratCirc_ne
-- name    : GlobalTheory.Hk3.LatModel.ratCirc_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:04:45.295227+00:00
-- url     : https://prove2.me/theorems/dce71dad-b4ff-55a5-95a7-aa5f60b04fdf
-- title:
--   Lat Model: rat Circ ne
-- statement:
--   The Lat Model construction uses the rat Circ ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryGl1UnitValuation.lean#L154-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryGl1UnitValuation.lean#L154-L163

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_18.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGl1UnitValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.LatModel
open Classical
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.LatModel.ratCirc_ne (x : AddCircle (1 : ℚ)) (hx : x ≠ 0) : ratCirc x ≠ 0 := by sorry
