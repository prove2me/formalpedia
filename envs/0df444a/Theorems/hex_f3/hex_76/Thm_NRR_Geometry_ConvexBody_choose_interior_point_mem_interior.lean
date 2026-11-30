-- Prove2me | Theorems.hex_f3.hex_76.Thm_NRR_Geometry_ConvexBody_choose_interior_point_mem_interior
-- name    : NRR.Geometry.ConvexBody.choose_interior_point_mem_interior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:10:47.993057+00:00
-- url     : https://prove2.me/theorems/f37693e7-5d0e-551a-814e-eb7190deb224
-- title:
--   Convex Body: choose interior point mem interior
-- statement:
--   The chosen interior point indeed lies in the interior of the body.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Interior.lean#L45-L47
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Interior.lean#L45-L47

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

theorem NRR.Geometry.ConvexBody.choose_interior_point_mem_interior (K : ConvexBody E) :
    K.choose_interior_point ∈ interior (K : Set E) := by sorry
