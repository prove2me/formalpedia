-- Prove2me | Theorems.hex_ef.hex_46.Thm_HumanVerification_CauchyCrofton_integral_abs_inner_circleVec
-- name    : HumanVerification.CauchyCrofton.integral_abs_inner_circleVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:56:41.482475+00:00
-- url     : https://prove2.me/theorems/ef4679d1-2278-5af7-b9f9-3b74914c0876
-- title:
--   Cauchy Crofton: integral abs inner circle Vec
-- statement:
--   Integral of the absolute projection of one edge over the unit circle.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L90-L103
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L90-L103

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.integral_abs_inner_circleVec (e : Point2) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), |(inner ℝ e (circleVec θ) : ℝ)|) = 4 * ‖e‖ := by sorry
