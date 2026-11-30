-- Prove2me | Theorems.hex_f7.hex_e3.Thm_Domain_Recursive_mem_decodeList_crossInner
-- name    : Domain.Recursive.mem_decodeList_crossInner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:30.754604+00:00
-- url     : https://prove2.me/theorems/f7e3ad6d-f1f2-5486-af2b-5114e1d7f2d8
-- title:
--   Recursive: mem decode List cross Inner
-- statement:
--   The Recursive construction uses the mem decode List cross Inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L127-L131
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L127-L131

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.mem_decodeList_crossInner {bop : ℕ → ℕ} (x c2 z : ℕ) :
    z ∈ decodeList (crossInner bop x c2) ↔ ∃ y ∈ decodeList c2, z = bop (Nat.pair x y) := by sorry
