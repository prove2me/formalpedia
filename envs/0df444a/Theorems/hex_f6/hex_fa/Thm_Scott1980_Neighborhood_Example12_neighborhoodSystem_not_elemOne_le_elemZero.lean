-- Prove2me | Theorems.hex_f6.hex_fa.Thm_Scott1980_Neighborhood_Example12_neighborhoodSystem_not_elemOne_le_elemZero
-- name    : Scott1980.Neighborhood.Example12.neighborhoodSystem.not_elemOne_le_elemZero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:01:34.430132+00:00
-- url     : https://prove2.me/theorems/f6fa8aad-f2bd-53e5-ba32-afe329bb3da9
-- title:
--   neighborhood System: not elem One le elem Zero
-- statement:
--   The neighborhood System construction uses the not elem One le elem Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example12.lean#L310-L314
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example12.lean#L310-L314

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example12
open Scott1980.Neighborhood.Example12.neighborhoodSystem
open NeighborhoodSystem

theorem Scott1980.Neighborhood.Example12.neighborhoodSystem.not_elemOne_le_elemZero : ¬ elemOne ≤ elemZero := by sorry
