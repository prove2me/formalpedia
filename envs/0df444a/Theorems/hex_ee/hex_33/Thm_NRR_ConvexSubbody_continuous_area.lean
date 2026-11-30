-- Prove2me | Theorems.hex_ee.hex_33.Thm_NRR_ConvexSubbody_continuous_area
-- name    : NRR.ConvexSubbody.continuous_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:34:12.450132+00:00
-- url     : https://prove2.me/theorems/ee33bb55-f4c5-5bba-ae0f-ab6b368d0865
-- title:
--   Convex Subbody: continuous area
-- statement:
--   **Continuity of the area functional** on the fixed-parent hyperspace.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L110-L113
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L110-L113

import Mathlib
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
set_option autoImplicit true
open MeasureTheory
open Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.continuous_area
    (K : Geometry.ConvexBody Plane) :
    Continuous fun C : ConvexSubbody K => C.area := by sorry
