-- Prove2me | Theorems.hex_fa.hex_9c.Thm_NRR_Geometry_ConvexBody_exists_isGreatest_image
-- name    : NRR.Geometry.ConvexBody.exists_isGreatest_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:48.533236+00:00
-- url     : https://prove2.me/theorems/fa9ce611-92e0-5cf5-8ae5-5ae63177d91b
-- title:
--   Convex Body: exists is Greatest image
-- statement:
--   The image of `K` under `x ↦ ⟪x, u⟫` has a greatest element, attained at a support point.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L63-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L63-L69

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.exists_isGreatest_image (K : ConvexBody E) (u : E) :
    ∃ x ∈ (K : Set E),
      IsGreatest ((fun x : E => (inner ℝ x u : ℝ)) '' (K : Set E)) (inner ℝ x u) := by sorry
