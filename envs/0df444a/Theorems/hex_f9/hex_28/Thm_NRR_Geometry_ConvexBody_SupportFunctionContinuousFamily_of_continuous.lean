-- Prove2me | Theorems.hex_f9.hex_28.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_of_continuous
-- name    : NRR.Geometry.ConvexBody.SupportFunctionContinuousFamily.of_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:45:05.746784+00:00
-- url     : https://prove2.me/theorems/f9282075-81eb-5f46-91e5-cc0f6e190b33
-- title:
--   Support Function Continuous Family: of continuous
-- statement:
--   The Support Function Continuous Family construction uses the of continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L58-L97
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L58-L97

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.SupportFunctionContinuousFamily.of_continuous
    {α : Type*} [TopologicalSpace α] {K : α → ConvexBody E}
    (hK : Continuous K) :
    SupportFunctionContinuousFamily K := by sorry
