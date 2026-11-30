-- Prove2me | Theorems.hex_f6.hex_08.Thm_Scott1980_Neighborhood_Exercise722_capNonempty_iff_consistent
-- name    : Scott1980.Neighborhood.Exercise722.capNonempty_iff_consistent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:04.121047+00:00
-- url     : https://prove2.me/theorems/f608735e-e92d-5727-84ed-86f2b78019c8
-- title:
--   Exercise722: cap Nonempty iff consistent
-- statement:
--   The Exercise722 construction uses the cap Nonempty iff consistent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Decide.lean#L472-L474
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Decide.lean#L472-L474

import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
import Definitions.hex_97.hex_77.Def_Scott1980_Neighborhood_Exercise722Cat
import Definitions.hex_ab.hex_c8.Def_Scott1980_Neighborhood_Exercise722Words
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
variable {σ₁ σ₂ : Type}
variable {σ : Type}

theorem Scott1980.Neighborhood.Exercise722.capNonempty_iff_consistent (a b : SExpr) :
    (denote a ∩ denote b).Nonempty ↔ consistentB a b = true := by sorry
