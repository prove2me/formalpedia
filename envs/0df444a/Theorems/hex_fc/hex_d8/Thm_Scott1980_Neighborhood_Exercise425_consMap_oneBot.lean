-- Prove2me | Theorems.hex_fc.hex_d8.Thm_Scott1980_Neighborhood_Exercise425_consMap_oneBot
-- name    : Scott1980.Neighborhood.Exercise425.consMap_oneBot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:34:37.793324+00:00
-- url     : https://prove2.me/theorems/fcd8c66e-62de-58d3-9d0e-c494abb06b48
-- title:
--   Exercise425: cons Map one Bot
-- statement:
--   `1·(1ⁿ⊥) = 1ⁿ⁺¹⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise425.lean#L163-L173
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise425.lean#L163-L173

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Mathlib.Tactic
import Definitions.hex_42.hex_aa.Def_Scott1980_Neighborhood_Exercise425
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise425
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise425.consMap_oneBot (n : ℕ) : consMap.toElementMap (oneBot n) = oneBot (n + 1) := by sorry
