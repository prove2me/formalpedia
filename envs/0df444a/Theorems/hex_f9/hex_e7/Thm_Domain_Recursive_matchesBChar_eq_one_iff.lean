-- Prove2me | Theorems.hex_f9.hex_e7.Thm_Domain_Recursive_matchesBChar_eq_one_iff
-- name    : Domain.Recursive.matchesBChar_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:06:24.910519+00:00
-- url     : https://prove2.me/theorems/f9e7df41-ecc0-54b3-9866-72788b8c96bd
-- title:
--   Recursive: matches BChar eq one iff
-- statement:
--   The Recursive construction uses the matches BChar eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3295-L3361
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3295-L3361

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
open Scott1980.Neighborhood Exercise722
set_option maxHeartbeats 1600000

theorem Domain.Recursive.matchesBChar_eq_one_iff {fuel : ℕ} {e : SExpr} {w : List Bool}
    (h : c9b5_sexprDepth e ≤ fuel) :
    matchesBChar fuel (c9b5_sexprGodelEncode e) (c9b5_encodeListBool w) = 1 ↔
      matchesB e w = true := by sorry
