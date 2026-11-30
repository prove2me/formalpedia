-- Prove2me | Theorems.hex_ef.hex_3c.Thm_Scott1980_Neighborhood_smashRetraction_le_idMap
-- name    : Scott1980.Neighborhood.smashRetraction_le_idMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:51.007639+00:00
-- url     : https://prove2.me/theorems/ef3c68bf-26cd-5874-8353-9e977df0763d
-- title:
--   Neighborhood: smash Retraction le id Map
-- statement:
--   The Neighborhood construction uses the smash Retraction le id Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L192-L200
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L192-L200

import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_4a.hex_ac.Def_Scott1980_Neighborhood_Example84b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.smashRetraction_le_idMap : smashRetraction (D := D) (E := E) ≤ idMap (prod D E) := by sorry
