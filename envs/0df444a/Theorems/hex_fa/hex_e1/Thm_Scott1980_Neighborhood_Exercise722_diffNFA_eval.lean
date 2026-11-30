-- Prove2me | Theorems.hex_fa.hex_e1.Thm_Scott1980_Neighborhood_Exercise722_diffNFA_eval
-- name    : Scott1980.Neighborhood.Exercise722.diffNFA_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:01.63326+00:00
-- url     : https://prove2.me/theorems/fae1b538-9361-5315-89d9-9e3706eddf34
-- title:
--   Exercise722: diff NFA eval
-- statement:
--   The Exercise722 construction uses the diff NFA eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L289-L293
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L289-L293

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set

theorem Scott1980.Neighborhood.Exercise722.diffNFA_eval (e1 e2 : SExpr) (w : List Bool) :
    (diffNFA e1 e2).eval w = {(evalFin e1 w, evalFin e2 w)} := by sorry
