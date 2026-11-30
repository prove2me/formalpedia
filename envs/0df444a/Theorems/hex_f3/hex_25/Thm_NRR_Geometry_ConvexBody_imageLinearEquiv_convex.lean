-- Prove2me | Theorems.hex_f3.hex_25.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_convex
-- name    : NRR.Geometry.ConvexBody.imageLinearEquiv_convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:59:40.608054+00:00
-- url     : https://prove2.me/theorems/f325c4d2-43fc-5de8-8bee-5ff908fb1377
-- title:
--   Convex Body: image Linear Equiv convex
-- statement:
--   Convexity of a linear-equivalence image.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L100-L102
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L100-L102

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem NRR.Geometry.ConvexBody.imageLinearEquiv_convex (K : ConvexBody E) (e : E ≃L[ℝ] F) :
    Convex ℝ ((K.imageLinearEquiv e : ConvexBody F) : Set F) := by sorry
