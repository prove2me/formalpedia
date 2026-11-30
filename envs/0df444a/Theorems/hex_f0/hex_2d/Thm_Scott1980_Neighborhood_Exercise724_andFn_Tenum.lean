-- Prove2me | Theorems.hex_f0.hex_2d.Thm_Scott1980_Neighborhood_Exercise724_andFn_Tenum
-- name    : Scott1980.Neighborhood.Exercise724.andFn_Tenum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:24:24.799329+00:00
-- url     : https://prove2.me/theorems/f02d8257-f83d-547b-8b56-9246b70317de
-- title:
--   Exercise724: and Fn Tenum
-- statement:
--   The Exercise724 construction uses the and Fn Tenum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1295-L1301
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1295-L1301

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)

theorem Scott1980.Neighborhood.Exercise724.andFn_Tenum (n m : ℕ) :
    andFn (Tenum n) (Tenum m) = Tenum (andCode (min n 2) (min m 2)) := by sorry
