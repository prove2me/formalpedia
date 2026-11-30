-- Prove2me | Theorems.hex_f1.hex_dc.Thm_NRR_Geometry_circleVec_mem_unitSphere
-- name    : NRR.Geometry.circleVec_mem_unitSphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:04:18.285717+00:00
-- url     : https://prove2.me/theorems/f1dc0678-f76f-5618-be1b-9ca92c106239
-- title:
--   Geometry: circle Vec mem unit Sphere
-- statement:
--   `circleVec θ` lies on the unit sphere centered at the origin.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L68-L70
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L68-L70

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory

theorem NRR.Geometry.circleVec_mem_unitSphere (θ : ℝ) :
    circleVec θ ∈ Metric.sphere (0 : Plane) 1 := by sorry
