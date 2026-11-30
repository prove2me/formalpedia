-- Prove2me | Theorems.hex_e2.hex_35.Thm_Domain_Recursive_encodeList_drop_le
-- name    : Domain.Recursive.encodeList_drop_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:43.822137+00:00
-- url     : https://prove2.me/theorems/e235b86f-27ee-524b-a079-3fe26d496a76
-- title:
--   Recursive: encode List drop le
-- statement:
--   Dropping a suffix never increases the Gödel code.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2835-L2846
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2835-L2846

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

theorem Domain.Recursive.encodeList_drop_le (l : List ℕ) : ∀ n, encodeList (l.drop n) ≤ encodeList l := by sorry
