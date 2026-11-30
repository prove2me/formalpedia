-- Prove2me | Theorems.hex_e1.hex_e9.Thm_Scott1980_Neighborhood_Exercise418_zero_ne_succMap
-- name    : Scott1980.Neighborhood.Exercise418.zero_ne_succMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:22:27.455954+00:00
-- url     : https://prove2.me/theorems/e1e965ca-43e5-5a79-bf86-9c6b89af648e
-- title:
--   Exercise418: zero ne succ Map
-- statement:
--   **Exercise 4.18 (Scott 1981, PRG-19).** `0̂` is not in the image of `succ` — Peano's
--   "zero is not a successor".
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise418.lean#L107-L109
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise418.lean#L107-L109

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_5f.hex_ce.Def_Scott1980_Neighborhood_Exercise418
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise418
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap Example43

theorem Scott1980.Neighborhood.Exercise418.zero_ne_succMap (n : ℕ) : natElem 0 ≠ succMap.toElementMap (natElem n) := by sorry
