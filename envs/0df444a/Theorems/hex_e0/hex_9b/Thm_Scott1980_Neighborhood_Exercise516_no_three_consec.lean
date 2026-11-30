-- Prove2me | Theorems.hex_e0.hex_9b.Thm_Scott1980_Neighborhood_Exercise516_no_three_consec
-- name    : Scott1980.Neighborhood.Exercise516.no_three_consec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:21:29.766533+00:00
-- url     : https://prove2.me/theorems/e09b7576-ba77-5d57-8ccf-1340800b4745
-- title:
--   Exercise516: no three consec
-- statement:
--   **No three consecutive equal symbols** (the period-`1` case): `¬ (tm j = tm (j+1) ∧
--   tm (j+1) = tm (j+2))`. If both held, `j` and `j+1` would both be odd.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L50-L56
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L50-L56

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Exercise516.no_three_consec (j : ℕ) : ¬ (tm j = tm (j + 1) ∧ tm (j + 1) = tm (j + 2)) := by sorry
