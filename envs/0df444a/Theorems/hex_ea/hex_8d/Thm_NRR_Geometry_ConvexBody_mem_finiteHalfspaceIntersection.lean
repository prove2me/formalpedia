-- Prove2me | Theorems.hex_ea.hex_8d.Thm_NRR_Geometry_ConvexBody_mem_finiteHalfspaceIntersection
-- name    : NRR.Geometry.ConvexBody.mem_finiteHalfspaceIntersection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:25:57.576744+00:00
-- url     : https://prove2.me/theorems/ea8d8f3e-9a75-4d8a-8bb5-deca68267dc6
-- title:
--   Convex Body: mem finite Halfspace Intersection
-- statement:
--   Membership in a finite halfspace intersection.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/HalfspaceFiniteIntersectionAreaContinuity.lean#L76-L80
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/HalfspaceFiniteIntersectionAreaContinuity.lean#L76-L80

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
import Definitions.hex_6c.hex_f8.Def_NRR_HalfSpaceCutAreaContinuity
import Definitions.hex_34.hex_c7.Def_NRR_Geometry_HalfspaceFiniteIntersectionAreaContinuity
set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
variable {ι : Type*}

theorem NRR.Geometry.ConvexBody.mem_finiteHalfspaceIntersection
    (K : ConvexBody Plane) (u : ι → Plane) (c : ι → ℝ) (x : Plane) :
    x ∈ finiteHalfspaceIntersection K u c ↔
      x ∈ (K : Set Plane) ∧ ∀ i, ⟪u i, x⟫ ≤ c i := by sorry
