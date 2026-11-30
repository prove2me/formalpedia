-- Prove2me | Theorems.hex_f6.hex_9f.Thm_Scott1980_Neighborhood_ApproximableMap_pfix_eq_fixElement_recOp
-- name    : Scott1980.Neighborhood.ApproximableMap.pfix_eq_fixElement_recOp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:53:46.100515+00:00
-- url     : https://prove2.me/theorems/f69fd6bb-dbb2-5149-84b2-501f4d94998d
-- title:
--   Approximable Map: pfix eq fix Element rec Op
-- statement:
--   **Proposition 5.4 (Scott 1981, PRG-19).** `λx. !y. τ(x, y) = !g. λx. τ(x, g(x))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition54.lean#L81-L127
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition54.lean#L81-L127

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_59.hex_63.Def_Scott1980_Neighborhood_Proposition54
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.pfix_eq_fixElement_recOp (τ : ApproximableMap (prod V V) V) :
    pfix τ = toApproxMap (recOp τ).fixElement := by sorry
