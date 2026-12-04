-- Prove2me | Theorems.hex_e9.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_isArithVar_pt_f1f76f742fe4
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_isArithVar_pt_f1f76f742fe4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:02:41.897153+00:00
-- url     : https://prove2.me/theorems/e92a340b-74be-5a8c-9a78-053c95c22575
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt is Arith Var pt f1f76f742fe4: P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt is Arith Var pt f1f76f74
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt is Arith Var pt f1f76f742fe4 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt is Arith Var pt f1f76f742fe4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveClosedPointChart.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveClosedPointChart.lean#L38-L41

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

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_isArithVar_pt_f1f76f742fe4 (hP : IsArithVar (mCoordIdeal y) 1) (hf : ∀ k, y ⟨k, f k⟩ ≠ 0) :
    IsArithVar (mCoordIdeal (pt y f)) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveClosedPointChartAlt».«isArithVar_pt» := P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_isArithVar_pt_f1f76f742fe4
