-- Prove2me | Theorems.hex_e4.hex_69.Thm_Scott1980_Neighborhood_Exercise326_cond_false
-- name    : Scott1980.Neighborhood.Exercise326.cond_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:47:41.039129+00:00
-- url     : https://prove2.me/theorems/e4694c25-2608-50bb-980c-843f0c37195c
-- title:
--   Exercise326: cond false
-- statement:
--   **Exercise 3.26(ii) (Scott 1981, PRG-19).** `cond(false, x, y) = y`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326.lean#L246-L267
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326.lean#L246-L267

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise326
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*}
variable (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.Exercise326.cond_false (x y : V.Element) :
    (cond V).toElementMap (pair Example23.falseElt (pair x y)) = y := by sorry
