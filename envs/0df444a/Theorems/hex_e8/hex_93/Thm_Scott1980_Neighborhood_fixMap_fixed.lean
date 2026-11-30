-- Prove2me | Theorems.hex_e8.hex_93.Thm_Scott1980_Neighborhood_fixMap_fixed
-- name    : Scott1980.Neighborhood.fixMap_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:10:22.684387+00:00
-- url     : https://prove2.me/theorems/e893d282-f9b7-4b9f-9075-fd1fa8004739
-- title:
--   Neighborhood: fix Map fixed
-- statement:
--   **Theorem 4.2(i) (Scott 1981, PRG-19).** `fix(f) = f(fix(f))`: the value of `fix` is a fixed
--   point of the argument. (Equivalently `eval(f, fix(f)) = fix(f)` by `evalMap_apply`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L305-L308
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L305-L308

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open ApproximableMap

theorem Scott1980.Neighborhood.fixMap_fixed (V : NeighborhoodSystem α) (φ : (funSpace V V).Element) :
    (toApproxMap φ).toElementMap ((fixMap V).toElementMap φ) = (fixMap V).toElementMap φ := by sorry
