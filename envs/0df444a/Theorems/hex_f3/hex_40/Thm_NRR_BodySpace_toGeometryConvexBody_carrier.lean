-- Prove2me | Theorems.hex_f3.hex_40.Thm_NRR_BodySpace_toGeometryConvexBody_carrier
-- name    : NRR.BodySpace.toGeometryConvexBody_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:43:26.842186+00:00
-- url     : https://prove2.me/theorems/f340e964-39d1-509a-9872-bb40b141d374
-- title:
--   Body Space: to Geometry Convex Body carrier
-- statement:
--   The Body Space construction uses the to Geometry Convex Body carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PositiveArea.lean#L98-L102
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PositiveArea.lean#L98-L102

import Mathlib
import Definitions.hex_76.hex_d8.Def_NRR_BodySpace_Compactness
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.BodySpace.toGeometryConvexBody_carrier
    (C : BodySpace K A) (hA : 0 < A) :
    (C.toGeometryConvexBody hA : Set Plane) =
      (C.body : Set Plane) := by sorry

attribute [defeq] NRR.BodySpace.toGeometryConvexBody_carrier
