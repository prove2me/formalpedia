-- Prove2me | Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
-- name    : NRR.ConvexSubbody.isCompact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:02.569035+00:00
-- url     : https://prove2.me/theorems/e3a7f9e2-c706-40e2-a37d-56321a37fe04
-- title:
--   Convex Subbody: is Compact
-- statement:
--   The carrier of a subbody is compact.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L67-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L67-L69

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact

set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.isCompact (C : ConvexSubbody K) :
    IsCompact (C.body : Set Plane) := by sorry
