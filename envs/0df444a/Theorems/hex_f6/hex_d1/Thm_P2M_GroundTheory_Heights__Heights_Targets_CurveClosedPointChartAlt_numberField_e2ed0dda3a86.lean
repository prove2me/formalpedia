-- Prove2me | Theorems.hex_f6.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_numberField_e2ed0dda3a86
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_numberField_e2ed0dda3a86
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:02:42.211839+00:00
-- url     : https://prove2.me/theorems/f6d19d4c-514a-52de-a984-3e7b6f36c6c7
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt number Field e2ed0dda3a86: P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt number Field e2ed0dda3a86
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt number Field e2ed0dda3a86 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt number Field e2ed0dda3a86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveClosedPointChart.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveClosedPointChart.lean#L31-L36

import Mathlib
import Definitions.hex_55.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChart
import Definitions.hex_3c.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PClosedPointChart
import Definitions.hex_14.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PClosedPointUnitSection
import Definitions.hex_81.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveClosedPointChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveClosedPointChartAlt
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω] (y : (Σ k, ι k) → Ω) (f : ∀ k, ι k)
variable {y f}

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_numberField_e2ed0dda3a86 (hP : IsArithVar (mCoordIdeal y) 1) (hf : ∀ k, y ⟨k, f k⟩ ≠ 0) : NumberField (fld y f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveClosedPointChartAlt».«numberField» := P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_numberField_e2ed0dda3a86
