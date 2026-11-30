-- Prove2me | Theorems.hex_de.hex_90.Thm_Domain_Recursive_decodeList_eq_nil_iff
-- name    : Domain.Recursive.decodeList_eq_nil_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:02:41.105419+00:00
-- url     : https://prove2.me/theorems/de904a15-5da3-487f-9bb3-5b124f464771
-- title:
--   Recursive: decode List eq nil iff
-- statement:
--   The Recursive construction uses the decode List eq nil iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2490-L2495
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2490-L2495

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

theorem Domain.Recursive.decodeList_eq_nil_iff (c : ℕ) : decodeList c = [] ↔ c = 0 := by sorry
