-- Prove2me | Theorems.hex_e0.hex_0c.Thm_NRR_Geometry_planarPerimeter_neg
-- name    : NRR.Geometry.planarPerimeter_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:02:44.368078+00:00
-- url     : https://prove2.me/theorems/e00c4ed3-737f-5b3b-a20f-42836d865876
-- title:
--   Geometry: planar Perimeter neg
-- statement:
--   **Reflection / negation invariance** of the planar perimeter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterTransform.lean#L76-L83
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterTransform.lean#L76-L83

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody

theorem NRR.Geometry.planarPerimeter_neg
    (K : ConvexBody Plane) :
    planarPerimeter K.neg = planarPerimeter K := by sorry
