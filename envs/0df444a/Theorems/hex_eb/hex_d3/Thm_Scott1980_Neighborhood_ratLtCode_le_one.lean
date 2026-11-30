-- Prove2me | Theorems.hex_eb.hex_d3.Thm_Scott1980_Neighborhood_ratLtCode_le_one
-- name    : Scott1980.Neighborhood.ratLtCode_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:12:56.317265+00:00
-- url     : https://prove2.me/theorems/ebd35974-c29c-5c92-9b7f-acee1b0f5fc1
-- title:
--   Neighborhood: rat Lt Code le one
-- statement:
--   The Neighborhood construction uses the rat Lt Code le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L167-L167
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L167-L167

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.ratLtCode_le_one (t : ℕ) : ratLtCode t ≤ 1 := by sorry
