-- Prove2me | Theorems.hex_e1.hex_9a.Thm_Scott1980_Neighborhood_finitary_prodComb
-- name    : Scott1980.Neighborhood.finitary_prodComb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:48:31.389794+00:00
-- url     : https://prove2.me/theorems/e19a9bc2-264a-57b5-b8da-6cdc44c094dd
-- title:
--   Neighborhood: finitary prod Comb
-- statement:
--   **Proposition 8.10(b), `×`-case.** `a, b` finitary projections `⟹` `a × b` is finitary, with
--   witnessing domain `D_a × D_b`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810b.lean#L166-L169
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810b.lean#L166-L169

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

theorem Scott1980.Neighborhood.finitary_prodComb (ha : IsFinitaryProjection a) (hb : IsFinitaryProjection b) :
    IsFinitary (prodComb a b) := by sorry
