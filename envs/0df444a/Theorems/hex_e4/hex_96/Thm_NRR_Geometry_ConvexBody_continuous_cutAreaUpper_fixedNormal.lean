-- Prove2me | Theorems.hex_e4.hex_96.Thm_NRR_Geometry_ConvexBody_continuous_cutAreaUpper_fixedNormal
-- name    : NRR.Geometry.ConvexBody.continuous_cutAreaUpper_fixedNormal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:30:28.510601+00:00
-- url     : https://prove2.me/theorems/e496680c-f2b3-597b-ac22-d5b59e0f8c5f
-- title:
--   Convex Body: continuous cut Area Upper fixed Normal
-- statement:
--   **Continuity of the upper fixed-normal cut area** in the threshold, for a nonzero normal.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutAreaContinuity.lean#L80-L88
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutAreaContinuity.lean#L80-L88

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

theorem NRR.Geometry.ConvexBody.continuous_cutAreaUpper_fixedNormal
    (K : ConvexBody Plane) (u : Plane) (hu : u ≠ 0) :
    Continuous fun c : ℝ => cutAreaUpper K u c := by sorry
