-- Prove2me | Theorems.hex_fc.hex_97.Thm_Scott1980_Neighborhood_TD_trichotomy
-- name    : Scott1980.Neighborhood.TD_trichotomy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:47:42.670152+00:00
-- url     : https://prove2.me/theorems/fc977657-cc87-597a-9da5-39616bdf6ce3
-- title:
--   Neighborhood: TD trichotomy
-- statement:
--   **`T`'s elements, named via `Example23`.** The three-way classification of `Example12`,
--   restated with `Example23`'s `⊥`/`true`/`false` names (they are the *same* terms by `rfl`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L276-L278
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L276-L278

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u

theorem Scott1980.Neighborhood.TD_trichotomy (t : TD.Element) :
    t = Example23.botElt ∨ t = Example23.trueElt ∨ t = Example23.falseElt := by sorry
