-- Prove2me | Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
-- name    : NRR.Geometry.ConvexBody.closure_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:04:03.152929+00:00
-- url     : https://prove2.me/theorems/dc9bf609-d985-555e-8847-5315e7490588
-- title:
--   Convex Body: closure eq
-- statement:
--   The closure of a convex body is the body itself, since it is closed.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L64-L66
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L64-L66

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [T2Space E] [AddCommMonoid E] [Module ℝ E]

theorem NRR.Geometry.ConvexBody.closure_eq (K : ConvexBody E) :
    closure (K : Set E) = (K : Set E) := by sorry
