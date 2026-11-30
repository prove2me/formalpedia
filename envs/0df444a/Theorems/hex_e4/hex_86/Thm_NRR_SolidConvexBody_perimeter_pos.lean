-- Prove2me | Theorems.hex_e4.hex_86.Thm_NRR_SolidConvexBody_perimeter_pos
-- name    : NRR.SolidConvexBody.perimeter_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:34:22.411841+00:00
-- url     : https://prove2.me/theorems/e486bb04-c47d-5021-8c9d-16446aed97c7
-- title:
--   Solid Convex Body: perimeter pos
-- statement:
--   A solid convex body has strictly positive perimeter, wrapping the implemented
--   `planarPerimeter_pos`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/AreaPerimeter.lean#L66-L67
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/AreaPerimeter.lean#L66-L67

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
import Definitions.hex_e6.hex_2c.Def_NRR_AreaPerimeter
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.SolidConvexBody

theorem NRR.SolidConvexBody.perimeter_pos (K : SolidConvexBody) : 0 < K.toConvexBody.perimeter := by sorry
