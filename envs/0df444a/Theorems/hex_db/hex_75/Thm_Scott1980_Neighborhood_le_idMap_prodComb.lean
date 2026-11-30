-- Prove2me | Theorems.hex_db.hex_75.Thm_Scott1980_Neighborhood_le_idMap_prodComb
-- name    : Scott1980.Neighborhood.le_idMap_prodComb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:33:48.05471+00:00
-- url     : https://prove2.me/theorems/db75150e-55ba-4840-8475-5ea6df871077
-- title:
--   Neighborhood: le id Map prod Comb
-- statement:
--   **Proposition 8.10, `×`-case, projection half.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L116-L130
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L116-L130

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.le_idMap_prodComb {a b : ApproximableMap U U} (ha : a ≤ idMap U) (hb : b ≤ idMap U) :
    prodComb a b ≤ idMap U := by sorry
