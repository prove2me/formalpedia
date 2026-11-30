-- Prove2me | Theorems.hex_ea.hex_1c.Thm_NRR_Geometry_ConvexBody_lowerCut_boundary_null
-- name    : NRR.Geometry.ConvexBody.lowerCut_boundary_null
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:22:52.246774+00:00
-- url     : https://prove2.me/theorems/ea1c1811-a034-50e4-a1cb-1e86c8df56e6
-- title:
--   Convex Body: lower Cut boundary null
-- statement:
--   The boundary slice `K ∩ {x | ⟪u, x⟫ = c}` of a fixed-normal cut has Lebesgue measure zero,
--   provided the normal `u` is nonzero. Derived from `NRR.Halfspace.hyperplane_null`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutAreaContinuity.lean#L45-L48
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutAreaContinuity.lean#L45-L48

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
import Definitions.hex_6c.hex_f8.Def_NRR_HalfSpaceCutAreaContinuity
set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.lowerCut_boundary_null
    (K : ConvexBody Plane) {u : Plane} (hu : u ≠ 0) (c : ℝ) :
    volume ((K : Set Plane) ∩ {x : Plane | ⟪u, x⟫ = c}) = 0 := by sorry
