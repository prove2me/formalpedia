-- Prove2me | Theorems.hex_fd.hex_ca.Thm_NRR_ConvexSubbody_continuous_toNonemptyCompacts
-- name    : NRR.ConvexSubbody.continuous_toNonemptyCompacts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:22:06.734687+00:00
-- url     : https://prove2.me/theorems/fdca62a9-b45b-5868-a520-cb1d7204c673
-- title:
--   Convex Subbody: continuous to Nonempty Compacts
-- statement:
--   The Convex Subbody construction uses the continuous to Nonempty Compacts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L60-L62
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L60-L62

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.continuous_toNonemptyCompacts :
    Continuous (ConvexSubbody.toNonemptyCompacts (K := K)) := by sorry
