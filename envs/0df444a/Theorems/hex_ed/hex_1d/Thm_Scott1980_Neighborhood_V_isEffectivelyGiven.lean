-- Prove2me | Theorems.hex_ed.hex_1d.Thm_Scott1980_Neighborhood_V_isEffectivelyGiven
-- name    : Scott1980.Neighborhood.V_isEffectivelyGiven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:48:10.57845+00:00
-- url     : https://prove2.me/theorems/ed1dc318-cd58-5532-843a-cd6fc0415c2b
-- title:
--   Neighborhood: V is Effectively Given
-- statement:
--   **Exercise 8.12(b) (Scott 1981, PRG-19).** `V` is effectively given.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/LevelSetPrimrec.lean#L695-L695
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/LevelSetPrimrec.lean#L695-L695

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.V_isEffectivelyGiven : V.IsEffectivelyGiven := by sorry
