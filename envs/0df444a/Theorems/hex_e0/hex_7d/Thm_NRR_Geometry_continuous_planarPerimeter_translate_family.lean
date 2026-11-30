-- Prove2me | Theorems.hex_e0.hex_7d.Thm_NRR_Geometry_continuous_planarPerimeter_translate_family
-- name    : NRR.Geometry.continuous_planarPerimeter_translate_family
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:32:29.746272+00:00
-- url     : https://prove2.me/theorems/e07dc691-4382-4770-80af-6a81ae51a022
-- title:
--   Geometry: continuous planar Perimeter translate family
-- statement:
--   **Translation corollary.** Translating each body by a (not necessarily continuous) vector field
--   preserves perimeter continuity, since the planar perimeter is translation invariant.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterContinuity.lean#L96-L101
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterContinuity.lean#L96-L101

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
import Theorems.hex_c8.hex_e4.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_translate
import Theorems.hex_56.hex_48.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_translate

set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory _root_.NRR.Geometry.ConvexBody
variable {α : Type*} [TopologicalSpace α]

theorem NRR.Geometry.continuous_planarPerimeter_translate_family
    (K : α → ConvexBody Plane)
    (hK : Continuous fun a => planarPerimeter (K a))
    (v : α → Plane) :
    Continuous fun a => planarPerimeter ((K a).translate (v a)) := by sorry
