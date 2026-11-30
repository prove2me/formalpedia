-- Prove2me | Theorems.hex_f3.hex_ac.Thm_Scott1980_Neighborhood_decodeRat_surjective
-- name    : Scott1980.Neighborhood.decodeRat_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:37:35.59821+00:00
-- url     : https://prove2.me/theorems/f3ac4003-978b-5be2-8c78-cf7e9bfdccce
-- title:
--   Neighborhood: decode Rat surjective
-- statement:
--   `decodeRat` is surjective: every rational number is `decodeRat` of some code (namely
--   `encodeRat q`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L96-L97
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L96-L97

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.decodeRat_surjective : Function.Surjective decodeRat := by sorry
