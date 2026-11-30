-- Prove2me | Theorems.hex_ed.hex_8e.Thm_Scott1980_Neighborhood_Exercise317_exists_not_mem_bitNbhd
-- name    : Scott1980.Neighborhood.Exercise317.exists_not_mem_bitNbhd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:42:28.157127+00:00
-- url     : https://prove2.me/theorems/ed8e4041-ff99-5d7a-a953-50805419befd
-- title:
--   Exercise317: exists not mem bit Nbhd
-- statement:
--   The Exercise317 construction uses the exists not mem bit Nbhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise317.lean#L57-L60
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise317.lean#L57-L60

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_70.hex_50.Def_Scott1980_Neighborhood_Exercise317
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise317
open Scott1980.Neighborhood NeighborhoodSystem ExampleB ApproximableMap

theorem Scott1980.Neighborhood.Exercise317.exists_not_mem_bitNbhd (b : Bool) : ∃ t : Token, t ∉ bitNbhd b := by sorry
