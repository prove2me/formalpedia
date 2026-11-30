-- Prove2me | Theorems.hex_ff.hex_ba.Thm_Scott1980_Neighborhood_ApproximableMap_pfix_isFixed
-- name    : Scott1980.Neighborhood.ApproximableMap.pfix_isFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:28:04.319004+00:00
-- url     : https://prove2.me/theorems/ffba2db5-fc95-54f4-8278-6f152e79c805
-- title:
--   Approximable Map: pfix is Fixed
-- statement:
--   `pfix τ` is a fixed point of `recOp τ` (pointwise: `τ(x, pfix τ x) = pfix τ x`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition54.lean#L76-L78
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition54.lean#L76-L78

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_59.hex_63.Def_Scott1980_Neighborhood_Proposition54
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.pfix_isFixed (τ : ApproximableMap (prod V V) V) (x : V.Element) :
    τ.toElementMap (pair x ((pfix τ).toElementMap x)) = (pfix τ).toElementMap x := by sorry
