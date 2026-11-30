-- Prove2me | Theorems.hex_f7.hex_59.Thm_NRR_SolidConvexBody_area_pos
-- name    : NRR.SolidConvexBody.area_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:48.5917+00:00
-- url     : https://prove2.me/theorems/f7591d01-1bc0-591c-801b-1f0df2dfdce9
-- title:
--   Solid Convex Body: area pos
-- statement:
--   A solid convex body has strictly positive area. (Alias of `area_pos_of_solid`.)
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConvexBody.lean#L141-L142
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConvexBody.lean#L141-L142

import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.SolidConvexBody

theorem NRR.SolidConvexBody.area_pos (K : SolidConvexBody) : 0 < K.toConvexBody.area := by sorry
