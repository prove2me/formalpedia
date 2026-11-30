-- Prove2me | Theorems.hex_f7.hex_4d.Thm_Domain_Recursive_allBinDigitsChar_le_one
-- name    : Domain.Recursive.allBinDigitsChar_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:04:38.38387+00:00
-- url     : https://prove2.me/theorems/f74df77a-33ed-56db-8815-de5df28904b7
-- title:
--   Recursive: all Bin Digits Char le one
-- statement:
--   The Recursive construction uses the all Bin Digits Char le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1793-L1794
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1793-L1794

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

theorem Domain.Recursive.allBinDigitsChar_le_one (c : ℕ) : allBinDigitsChar c ≤ 1 := by sorry
