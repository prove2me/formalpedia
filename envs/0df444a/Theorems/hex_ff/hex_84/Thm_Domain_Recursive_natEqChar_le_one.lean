-- Prove2me | Theorems.hex_ff.hex_84.Thm_Domain_Recursive_natEqChar_le_one
-- name    : Domain.Recursive.natEqChar_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:04:01.740893+00:00
-- url     : https://prove2.me/theorems/ff8455e1-a334-5c00-9ccd-6181495e319c
-- title:
--   Recursive: nat Eq Char le one
-- statement:
--   The Recursive construction uses the nat Eq Char le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2455-L2455
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2455-L2455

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

theorem Domain.Recursive.natEqChar_le_one (a b : ℕ) : natEqChar a b ≤ 1 := by sorry
