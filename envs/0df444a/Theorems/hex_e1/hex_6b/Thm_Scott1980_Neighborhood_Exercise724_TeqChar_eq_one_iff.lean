-- Prove2me | Theorems.hex_e1.hex_6b.Thm_Scott1980_Neighborhood_Exercise724_TeqChar_eq_one_iff
-- name    : Scott1980.Neighborhood.Exercise724.TeqChar_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:36:07.031033+00:00
-- url     : https://prove2.me/theorems/e16b1767-a0e7-518a-b8b2-2d068914753f
-- title:
--   Exercise724: Teq Char eq one iff
-- statement:
--   The Exercise724 construction uses the Teq Char eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1011-L1012
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1011-L1012

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)

theorem Scott1980.Neighborhood.Exercise724.TeqChar_eq_one_iff (a b : ℕ) : TeqChar a b = 1 ↔ a = b := by sorry
