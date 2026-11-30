-- Prove2me | Theorems.hex_ee.hex_a8.Thm_Scott1980_Neighborhood_ratLeCode_eq_one_iff
-- name    : Scott1980.Neighborhood.ratLeCode_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:04.582513+00:00
-- url     : https://prove2.me/theorems/eea8adfc-002c-55ab-97d0-72f0e7e62d34
-- title:
--   Neighborhood: rat Le Code eq one iff
-- statement:
--   **Correctness of `ratLeCode`**: it is `1` exactly when the decoded rationals compare `≤`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L148-L156
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L148-L156

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.ratLeCode_eq_one_iff (c1 c2 : ℕ) :
    ratLeCode (Nat.pair c1 c2) = 1 ↔ decodeRat c1 ≤ decodeRat c2 := by sorry
