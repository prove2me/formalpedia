-- Prove2me | Theorems.hex_ea.hex_fe.Thm_NRR_ConvexSubbody_mem_of_hausdorffDist_lt
-- name    : NRR.ConvexSubbody.mem_of_hausdorffDist_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:30:19.970141+00:00
-- url     : https://prove2.me/theorems/eafed820-f61f-501a-9f75-9c68430409d4
-- title:
--   Convex Subbody: mem of hausdorff Dist lt
-- statement:
--   The Convex Subbody construction uses the mem of hausdorff Dist lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/MembershipStability.lean#L63-L95
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/MembershipStability.lean#L63-L95

import Mathlib
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.mem_of_hausdorffDist_lt {D E : Set Plane} (hDconv : Convex ℝ D)
    (hDcomp : IsCompact D) (hDne : D.Nonempty)
    (hEbdd : Bornology.IsBounded E) (hEne : E.Nonempty)
    {x : Plane} {ε : ℝ} (hε : 0 < ε) (hball : Metric.closedBall x ε ⊆ E)
    (hdist : Metric.hausdorffDist D E < ε) : x ∈ D := by sorry
