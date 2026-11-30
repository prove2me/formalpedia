-- Prove2me | Theorems.hex_f1.hex_db.Thm_NRR_ConvexSubbody_subset_parent
-- name    : NRR.ConvexSubbody.subset_parent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:01:07.140252+00:00
-- url     : https://prove2.me/theorems/f1dba4a1-b114-585d-bec4-63b1b24854db
-- title:
--   Convex Subbody: subset parent
-- statement:
--   The carrier of a subbody is contained in the parent body.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L45-L47
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L45-L47

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.subset_parent (C : ConvexSubbody K) :
    (C.body : Set Plane) ⊆ (K : Set Plane) := by sorry
