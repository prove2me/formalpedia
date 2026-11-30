-- Prove2me | Theorems.hex_f6.hex_6d.Thm_NRR_BodySpace_continuous_perimeter
-- name    : NRR.BodySpace.continuous_perimeter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:45:39.605668+00:00
-- url     : https://prove2.me/theorems/f66d2291-533e-5d82-9bc2-c2ab82e308bb
-- title:
--   Body Space: continuous perimeter
-- statement:
--   **Perimeter continuity for positive lower area.** When `A > 0`, the planar (Cauchy) perimeter
--   of the solid bridge `toGeometryConvexBody` is continuous over `BodySpace K A`. This applies the
--   angle-width perimeter-continuity theorem `Geometry.ConvexBody.continuous_perimeter_of_angleWidth`
--   to the width-continuous family `BodySpace.widthContinuousFamily`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PerimeterContinuity.lean#L33-L40
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PerimeterContinuity.lean#L33-L40

import Mathlib
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Definitions.hex_e6.hex_2c.Def_NRR_AreaPerimeter
import Definitions.hex_ee.hex_83.Def_NRR_BodySpace_PerimeterContinuity
set_option autoImplicit true
open Filter Topology
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.BodySpace.continuous_perimeter
    (hA : 0 < A) :
    Continuous fun C : BodySpace K A =>
      (C.toGeometryConvexBody hA).perimeter := by sorry
