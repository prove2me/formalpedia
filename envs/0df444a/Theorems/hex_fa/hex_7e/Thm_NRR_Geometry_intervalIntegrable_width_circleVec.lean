-- Prove2me | Theorems.hex_fa.hex_7e.Thm_NRR_Geometry_intervalIntegrable_width_circleVec
-- name    : NRR.Geometry.intervalIntegrable_width_circleVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:08:28.072653+00:00
-- url     : https://prove2.me/theorems/fa7ec092-89e3-5291-9092-86003e13f9ab
-- title:
--   Geometry: interval Integrable width circle Vec
-- statement:
--   The width of a convex body along `circleVec` is interval-integrable on `[0, 2π]`; this is
--   the integrand of Cauchy's perimeter formula.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L106-L111
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L106-L111

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory

theorem NRR.Geometry.intervalIntegrable_width_circleVec
    (K : ConvexBody Plane) :
    IntervalIntegrable
      (fun θ : ℝ => ConvexBody.widthFunction K (circleVec θ))
      volume 0 (2 * Real.pi) := by sorry
