-- Prove2me | Theorems.hex_e5.hex_6a.Thm_Domain_Recursive_mem_decodeList_appendCode
-- name    : Domain.Recursive.mem_decodeList_appendCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:14.140535+00:00
-- url     : https://prove2.me/theorems/e56a5134-bba9-5ded-9ffe-4d531d171eef
-- title:
--   Recursive: mem decode List append Code
-- statement:
--   The Recursive construction uses the mem decode List append Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L73-L76
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L73-L76

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.mem_decodeList_appendCode (c1 c2 z : ℕ) :
    z ∈ decodeList (appendCode c1 c2) ↔ z ∈ decodeList c1 ∨ z ∈ decodeList c2 := by sorry
