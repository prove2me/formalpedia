-- Prove2me | Theorems.hex_fc.hex_6c.Thm_Scott1980_Neighborhood_decodeInt_encodeInt
-- name    : Scott1980.Neighborhood.decodeInt_encodeInt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:48:23.308344+00:00
-- url     : https://prove2.me/theorems/fc6cd0fa-6cfd-51e2-98c9-5c28911d5728
-- title:
--   Neighborhood: decode Int encode Int
-- statement:
--   **Exact round trip**: `decodeInt (encodeInt z) = z` for *every* `z : ℤ`, not just a canonical
--   sub-class of codes.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L64-L76
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L64-L76

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.decodeInt_encodeInt (z : ℤ) : decodeInt (encodeInt z) = z := by sorry
