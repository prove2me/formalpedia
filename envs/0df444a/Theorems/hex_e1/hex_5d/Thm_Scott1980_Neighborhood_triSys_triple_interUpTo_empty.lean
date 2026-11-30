-- Prove2me | Theorems.hex_e1.hex_5d.Thm_Scott1980_Neighborhood_triSys_triple_interUpTo_empty
-- name    : Scott1980.Neighborhood.triSys.triple_interUpTo_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:11:23.330391+00:00
-- url     : https://prove2.me/theorems/e15d23a6-933a-5c86-a8e6-659288054346
-- title:
--   tri Sys: triple inter Up To empty
-- statement:
--   The tri Sys construction uses the triple inter Up To empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L214-L217
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L214-L217

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.triSys

theorem Scott1980.Neighborhood.triSys.triple_interUpTo_empty : triSys.interUpTo triple 3 = (∅ : Set (Fin 3)) := by sorry
