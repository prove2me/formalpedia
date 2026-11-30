-- Prove2me | Theorems.hex_e8.hex_7e.Thm_Scott1980_Neighborhood_finitary_arrowComb
-- name    : Scott1980.Neighborhood.finitary_arrowComb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:10.262465+00:00
-- url     : https://prove2.me/theorems/e87e3f6f-3ac2-5873-b81e-7a741c8e5c63
-- title:
--   Neighborhood: finitary arrow Comb
-- statement:
--   **Proposition 8.10(b), `→`-case.** `a, b` finitary projections `⟹` `a → b` is finitary, with
--   witnessing domain `D_a → D_b`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810b.lean#L530-L533
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810b.lean#L530-L533

import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u v
variable {α β : Type u} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {a b : ApproximableMap U U}
variable (a b : ApproximableMap U U)

theorem Scott1980.Neighborhood.finitary_arrowComb (ha : IsFinitaryProjection a) (hb : IsFinitaryProjection b) :
    IsFinitary (arrowComb a b) := by sorry
