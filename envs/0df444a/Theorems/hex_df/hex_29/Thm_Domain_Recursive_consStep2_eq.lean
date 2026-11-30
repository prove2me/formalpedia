-- Prove2me | Theorems.hex_df.hex_29.Thm_Domain_Recursive_consStep2_eq
-- name    : Domain.Recursive.consStep2_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:17.57122+00:00
-- url     : https://prove2.me/theorems/df29f93a-ac6a-5ea2-aac6-d3854aa4dd04
-- title:
--   Recursive: cons Step2 eq
-- statement:
--   The Recursive construction uses the cons Step2 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L50-L52
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L50-L52

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.consStep2_eq (x acc params : ℕ) :
    consStep2 (Nat.pair x (Nat.pair acc params)) = Nat.pair x acc + 1 := by sorry
