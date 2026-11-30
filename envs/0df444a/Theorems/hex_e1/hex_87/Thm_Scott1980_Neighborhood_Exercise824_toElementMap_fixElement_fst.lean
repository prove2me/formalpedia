-- Prove2me | Theorems.hex_e1.hex_87.Thm_Scott1980_Neighborhood_Exercise824_toElementMap_fixElement_fst
-- name    : Scott1980.Neighborhood.Exercise824.toElementMap_fixElement_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:08:21.170191+00:00
-- url     : https://prove2.me/theorems/e187abf7-6a8b-5e76-bd9a-3bd5c417d2d3
-- title:
--   Exercise824: to Element Map fix Element fst
-- statement:
--   The Exercise824 construction uses the to Element Map fix Element fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L326-L332
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L326-L332

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.toElementMap_fixElement_fst (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E)) :
    s.toElementMap (paired s t).fixElement = (paired s t).fixElement.fst := by sorry
