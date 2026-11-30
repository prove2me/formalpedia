-- Prove2me | Theorems.hex_e7.hex_9d.Thm_Scott1980_Neighborhood_Exercise425_relateNToC1_bot
-- name    : Scott1980.Neighborhood.Exercise425.relateNToC1_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:36:26.643331+00:00
-- url     : https://prove2.me/theorems/e79d47f5-e528-5c85-a3c0-43cb989030b3
-- title:
--   Exercise425: relate NTo C1 bot
-- statement:
--   `relateNToC1(⊥) = ⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise425.lean#L213-L214
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise425.lean#L213-L214

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Mathlib.Tactic
import Definitions.hex_42.hex_aa.Def_Scott1980_Neighborhood_Exercise425
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise425
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise425.relateNToC1_bot : relateNToC1.toElementMap Example43.N.bot = C1.bot := by sorry
