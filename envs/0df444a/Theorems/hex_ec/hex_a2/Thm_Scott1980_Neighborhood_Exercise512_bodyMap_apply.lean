-- Prove2me | Theorems.hex_ec.hex_a2.Thm_Scott1980_Neighborhood_Exercise512_bodyMap_apply
-- name    : Scott1980.Neighborhood.Exercise512.bodyMap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:05:18.001265+00:00
-- url     : https://prove2.me/theorems/eca2d5ab-5d8e-5a00-84dd-dc10840e68ea
-- title:
--   Exercise512: body Map apply
-- statement:
--   Value of the loop body: `M(w, x) = cond(p(x), w(f(x)), x)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise512.lean#L71-L78
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise512.lean#L71-L78

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_13.hex_d5.Def_Scott1980_Neighborhood_Exercise512
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise512
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Exercise326 (cond TD)
variable {α : Type*} (V : NeighborhoodSystem α)
  (p : ApproximableMap V TD) (f : ApproximableMap V V)

theorem Scott1980.Neighborhood.Exercise512.bodyMap_apply (w : (funSpace V V).Element) (x : V.Element) :
    (bodyMap V p f).toElementMap (pair w x) =
      (cond V).toElementMap
        (pair (p.toElementMap x)
          (pair ((toApproxMap w).toElementMap (f.toElementMap x)) x)) := by sorry
