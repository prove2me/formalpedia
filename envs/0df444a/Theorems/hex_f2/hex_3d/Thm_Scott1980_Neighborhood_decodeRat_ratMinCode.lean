-- Prove2me | Theorems.hex_f2.hex_3d.Thm_Scott1980_Neighborhood_decodeRat_ratMinCode
-- name    : Scott1980.Neighborhood.decodeRat_ratMinCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:56:23.228492+00:00
-- url     : https://prove2.me/theorems/f23d6420-d504-571c-a1d1-09aefca2f251
-- title:
--   Neighborhood: decode Rat rat Min Code
-- statement:
--   The Neighborhood construction uses the decode Rat rat Min Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L211-L220
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L211-L220

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.decodeRat_ratMinCode (c1 c2 : ℕ) :
    decodeRat (ratMinCode (Nat.pair c1 c2)) = min (decodeRat c1) (decodeRat c2) := by sorry
