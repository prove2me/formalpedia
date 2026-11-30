-- Prove2me | Theorems.hex_ec.hex_03.Thm_NRR_BodySpace_continuous_body
-- name    : NRR.BodySpace.continuous_body
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:44:55.531353+00:00
-- url     : https://prove2.me/theorems/ec03b466-1600-4de7-a17a-e9fbd88a65f1
-- title:
--   Body Space: continuous body
-- statement:
--   The projection to the underlying subbody is continuous (it is the subtype inclusion).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PositiveArea.lean#L58-L60
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PositiveArea.lean#L58-L60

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

theorem NRR.BodySpace.continuous_body :
    Continuous (BodySpace.body (K := K) (A := A)) := by sorry
