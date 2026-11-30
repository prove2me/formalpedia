-- Prove2me | Theorems.hex_f0.hex_65.Thm_NRR_Geometry_ConvexBody_interior_subset
-- name    : NRR.Geometry.ConvexBody.interior_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:31:56.265833+00:00
-- url     : https://prove2.me/theorems/f065a7aa-6744-571b-9ec1-6e9ba77e0049
-- title:
--   Convex Body: interior subset
-- statement:
--   The interior of a convex body is contained in the body.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L32-L34
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L32-L34

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

theorem NRR.Geometry.ConvexBody.interior_subset (K : ConvexBody E) :
    interior (K : Set E) ⊆ (K : Set E) := by sorry
