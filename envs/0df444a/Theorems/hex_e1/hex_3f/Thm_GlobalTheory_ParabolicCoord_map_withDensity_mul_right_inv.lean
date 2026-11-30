-- Prove2me | Theorems.hex_e1.hex_3f.Thm_GlobalTheory_ParabolicCoord_map_withDensity_mul_right_inv
-- name    : GlobalTheory.ParabolicCoord.map_withDensity_mul_right_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:46:26.960133+00:00
-- url     : https://prove2.me/theorems/e13f8e21-a5b4-55b1-aa71-15a46e17c493
-- title:
--   Parabolic Coord: map with Density mul right inv
-- statement:
--   The Parabolic Coord construction uses the map with Density mul right inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientInvariance.lean#L9-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientInvariance.lean#L9-L28

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_8a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ParabolicCoord

theorem GlobalTheory.ParabolicCoord.map_withDensity_mul_right_inv {T : Type} [CommGroup T] [MeasurableSpace T]
    [MeasurableMul T] [MeasurableInv T] (μT : Measure T) [μT.IsMulRightInvariant]
    (δ : T →* ℝ≥0) (hδ : Measurable δ) (s : T) :
    (μT.withDensity fun t => ((δ t : ℝ≥0) : ℝ≥0∞)).map (fun t => t * s⁻¹)
      = ((δ s : ℝ≥0) : ℝ≥0∞) • μT.withDensity fun t => ((δ t : ℝ≥0) : ℝ≥0∞) := by sorry
