-- Prove2me | Theorems.hex_dd.hex_30.Thm_Domain_Recursive_decodeList_length_le
-- name    : Domain.Recursive.decodeList_length_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:57:09.102956+00:00
-- url     : https://prove2.me/theorems/dd303748-79f6-5949-8f53-0ac5f2332dff
-- title:
--   Recursive: decode List length le
-- statement:
--   The decoded list is no longer than its code.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L761-L770
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L761-L770

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.decodeList_length_le (c : ℕ) : (decodeList c).length ≤ c := by sorry
