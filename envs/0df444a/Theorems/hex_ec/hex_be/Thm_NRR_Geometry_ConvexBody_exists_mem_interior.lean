-- Prove2me | Theorems.hex_ec.hex_be.Thm_NRR_Geometry_ConvexBody_exists_mem_interior
-- name    : NRR.Geometry.ConvexBody.exists_mem_interior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:54:49.451334+00:00
-- url     : https://prove2.me/theorems/ecbe824f-15f8-562e-ad14-fa43d0560428
-- title:
--   Convex Body: exists mem interior
-- statement:
--   A convex body has an interior point.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L48-L50
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L48-L50

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

theorem NRR.Geometry.ConvexBody.exists_mem_interior (K : ConvexBody E) :
    ∃ x : E, x ∈ interior (K : Set E) := by sorry
