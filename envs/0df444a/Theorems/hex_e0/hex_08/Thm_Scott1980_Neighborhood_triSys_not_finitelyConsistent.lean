-- Prove2me | Theorems.hex_e0.hex_08.Thm_Scott1980_Neighborhood_triSys_not_finitelyConsistent
-- name    : Scott1980.Neighborhood.triSys.not_finitelyConsistent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:23:14.561382+00:00
-- url     : https://prove2.me/theorems/e0088e25-a298-4864-96d6-d2d85af62d34
-- title:
--   tri Sys: not finitely Consistent
-- statement:
--   **Exercise 1.18 — `family` is pairwise consistent but not consistent.** Its full triple has
--   empty intersection, so no `Z ∈ 𝒟` (i.e. no non-empty `Z`) lies below it.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L221-L227
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L221-L227

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.triSys

theorem Scott1980.Neighborhood.triSys.not_finitelyConsistent : ¬ triSys.FinitelyConsistent family := by sorry
