-- Prove2me | Theorems.hex_e5.hex_7b.Thm_Scott1980_Neighborhood_isFinitary_of_projectionPair
-- name    : Scott1980.Neighborhood.isFinitary_of_projectionPair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:46:08.329076+00:00
-- url     : https://prove2.me/theorems/e57b3525-c14b-579a-a1cc-28e192c7b271
-- title:
--   Neighborhood: is Finitary of projection Pair
-- statement:
--   **`IsFinitary` from a concrete projection-pair witness.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810b.lean#L105-L108
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810b.lean#L105-L108

import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u v
variable {α β : Type u} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.isFinitary_of_projectionPair (i : ApproximableMap D E) (j : ApproximableMap E D)
    (hji : j.comp i = idMap D) {g : ApproximableMap E E} (hg : g = i.comp j) :
    IsFinitary g := by sorry
