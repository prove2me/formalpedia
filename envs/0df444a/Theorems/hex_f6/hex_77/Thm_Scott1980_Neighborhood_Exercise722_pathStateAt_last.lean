-- Prove2me | Theorems.hex_f6.hex_77.Thm_Scott1980_Neighborhood_Exercise722_pathStateAt_last
-- name    : Scott1980.Neighborhood.Exercise722.pathStateAt_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:16.441395+00:00
-- url     : https://prove2.me/theorems/f67712c3-e3d2-5ecb-95da-751ddb43b9e0
-- title:
--   Exercise722: path State At last
-- statement:
--   The Exercise722 construction uses the path State At last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Decide.lean#L274-L280
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Decide.lean#L274-L280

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
variable {σ : Type} [Fintype σ] {M : NFA Bool σ}
omit [Fintype σ]

theorem Scott1980.Neighborhood.Exercise722.pathStateAt_last {s t : σ} {x : List Bool} (p : M.Path s t x) :
    pathStateAt p x.length (Nat.le_refl _) = t := by sorry
