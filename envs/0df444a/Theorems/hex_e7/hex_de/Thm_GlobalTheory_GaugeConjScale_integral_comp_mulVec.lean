-- Prove2me | Theorems.hex_e7.hex_de.Thm_GlobalTheory_GaugeConjScale_integral_comp_mulVec
-- name    : GlobalTheory.GaugeConjScale.integral_comp_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:36:17.235573+00:00
-- url     : https://prove2.me/theorems/e7deaa75-d792-5ea3-a6d3-fe3ba402b4c0
-- title:
--   Gauge Conj Scale: integral comp mul Vec
-- statement:
--   The Gauge Conj Scale construction uses the integral comp mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapConjGaugeMeasureEqInvDetSmul.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapConjGaugeMeasureEqInvDetSmul.lean#L13-L21

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_cb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptoticStatement
import Definitions.hex_2e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJLieCoordsConjLinearStatement
import Definitions.hex_b7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJMapConjEqSmulOfNormalizingStatement
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_4f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjGaugeMeasureEqInvDetSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.GaugeConjScale
open Topology Filter

theorem GlobalTheory.GaugeConjScale.integral_comp_mulVec {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (hL : L.det ≠ 0)
    (φ : (Fin d → ℝ) → ℝ) (hφ : Continuous φ) :
    ∫ t, φ (L *ᵥ t) = |L.det|⁻¹ * ∫ t, φ t := by sorry
