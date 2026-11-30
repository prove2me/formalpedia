-- Prove2me | Theorems.hex_f2.hex_f2.Thm_HumanVerification_CauchyCrofton_cPerimeter_scalePos
-- name    : HumanVerification.CauchyCrofton.cPerimeter_scalePos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:25:09.253942+00:00
-- url     : https://prove2.me/theorems/f2f21c83-1ad2-580d-bf80-e9e61e58a028
-- title:
--   Cauchy Crofton: c Perimeter scale Pos
-- statement:
--   Dilation law for the Cauchy perimeter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Basic.lean#L49-L53
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Basic.lean#L49-L53

import Definitions.hex_b7.hex_be.Def_HumanVerification_InternalModel
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Theorems.hex_e3.hex_e0.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_scalePos
import Theorems.hex_1e.hex_fc.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_scalePos

set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.cPerimeter_scalePos (K : Body) {r : ℝ} (hr : 0 < r) :
    cPerimeter (K.scalePos r hr) = ENNReal.ofReal r * cPerimeter K := by sorry
