-- Prove2me | Theorems.hex_f9.hex_49.Thm_Scott1980_Neighborhood_fixMap_toElementMap
-- name    : Scott1980.Neighborhood.fixMap_toElementMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:31:57.199513+00:00
-- url     : https://prove2.me/theorems/f949e619-2e23-58c8-9c99-abfda5f45c1c
-- title:
--   Neighborhood: fix Map to Element Map
-- statement:
--   **Theorem 4.2 (Scott 1981, PRG-19) — Scott's equation (∗).** The elementwise action of `fix` is
--   the least fixed point of the corresponding map: `fix.toElementMap φ = fix(toApproxMap φ)`. The
--   forward inclusion (`⊆ x`) is `exists_principal_iterMap`; the reverse is monotonicity of `fix` along
--   `↑W ⊑ toApproxMap φ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L286-L301
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L286-L301

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open ApproximableMap

theorem Scott1980.Neighborhood.fixMap_toElementMap (V : NeighborhoodSystem α) (φ : (funSpace V V).Element) :
    (fixMap V).toElementMap φ = (toApproxMap φ).fixElement := by sorry
