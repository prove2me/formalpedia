-- Prove2me | Theorems.hex_e2.hex_0f.Thm_Scott1980_Neighborhood_exercise_8_25_universal
-- name    : Scott1980.Neighborhood.exercise_8_25_universal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:18:14.0569+00:00
-- url     : https://prove2.me/theorems/e20fd03b-f76e-449c-a0e7-496be8317808
-- title:
--   Neighborhood: exercise 8 25 universal
-- statement:
--   **Exercise 8.25 (Scott 1981, PRG-19), non-triviality/universality.** The solution domain `D`
--   of `exercise_8_25` contains a genuine embedded copy of the universal domain `𝒰` (`𝒰 ⊴ D`), so it is
--   certainly not the one-point domain, and is in fact universal: every countable neighbourhood system
--   embeds (up to isomorphism) into `𝒰`, hence into `D`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825.lean#L105-L106
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825.lean#L105-L106

import Definitions.hex_db.hex_27.Def_Scott1980_Neighborhood_Exercise825Unit
import Definitions.hex_8f.hex_25.Def_Scott1980_Neighborhood_Exercise825FixedPoint
import Definitions.hex_85.hex_72.Def_Scott1980_Neighborhood_Exercise825
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem Scott1980.Neighborhood.exercise_8_25_universal : U ⊴ fixedNbhd (Exercise823.fixOp (tOpMap cCombinator)) := by sorry
