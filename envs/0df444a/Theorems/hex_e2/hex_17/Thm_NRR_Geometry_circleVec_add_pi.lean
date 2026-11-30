-- Prove2me | Theorems.hex_e2.hex_17.Thm_NRR_Geometry_circleVec_add_pi
-- name    : NRR.Geometry.circleVec_add_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:05:20.316056+00:00
-- url     : https://prove2.me/theorems/e2171343-16d7-54c3-8a30-da28e69e5d41
-- title:
--   Geometry: circle Vec add pi
-- statement:
--   Antipodal shift: `circleVec (θ + π) = - circleVec θ`. Useful for width symmetry.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L91-L94
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L91-L94

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory

theorem NRR.Geometry.circleVec_add_pi (θ : ℝ) :
    circleVec (θ + Real.pi) = - circleVec θ := by sorry
