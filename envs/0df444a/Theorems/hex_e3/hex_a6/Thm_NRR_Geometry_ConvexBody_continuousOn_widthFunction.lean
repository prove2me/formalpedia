-- Prove2me | Theorems.hex_e3.hex_a6.Thm_NRR_Geometry_ConvexBody_continuousOn_widthFunction
-- name    : NRR.Geometry.ConvexBody.continuousOn_widthFunction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:04:01.736946+00:00
-- url     : https://prove2.me/theorems/e3a6aec7-3d8e-5c1a-933a-7d5af1463753
-- title:
--   Convex Body: continuous On width Function
-- statement:
--   **Continuity on a set.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthContinuity.lean#L54-L57
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthContinuity.lean#L54-L57

import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.continuousOn_widthFunction
    (K : ConvexBody E) (s : Set E) :
    ContinuousOn (fun u : E => widthFunction K u) s := by sorry
