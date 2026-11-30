-- Prove2me | Theorems.hex_e4.hex_78.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_of_chart_continuousOn_16fccfee7df0
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_of_chart_continuousOn_16fccfee7df0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:15:18.710602+00:00
-- url     : https://prove2.me/theorems/e478e59a-50b5-5a0e-b9ca-38b406211932
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit continuous On of chart continuous On 16fccfee7df0: P2 M Ground Theory Heights  Heights Analytic Limit continuous On of chart continuous On 16fccfee7d
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit continuous On of chart continuous On 16fccfee7df0 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit continuous On of chart continuous On 16fccfee7df0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PChartCont.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PChartCont.lean#L9-L26

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_49.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PChartCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_of_chart_continuousOn_16fccfee7df0 {X : Type} [TopologicalSpace X] {D : ℕ} (A : FinHolAtlas D X)
    {U : Set X} (hU : IsOpen U) {E : Type} [TopologicalSpace E] (h : X → E)
    (hc : ∀ j, ContinuousOn (h ∘ (A.chart j).symm) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U)) :
    ContinuousOn h U := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«continuousOn_of_chart_continuousOn» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_of_chart_continuousOn_16fccfee7df0
