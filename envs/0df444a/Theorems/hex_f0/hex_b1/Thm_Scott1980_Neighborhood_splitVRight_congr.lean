-- Prove2me | Theorems.hex_f0.hex_b1.Thm_Scott1980_Neighborhood_splitVRight_congr
-- name    : Scott1980.Neighborhood.splitVRight_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:36:32.491774+00:00
-- url     : https://prove2.me/theorems/f0b1a6de-0d23-5793-81f3-6d0c56c39602
-- title:
--   Neighborhood: split VRight congr
-- statement:
--   **`ComputableBisection.right_congr` for `splitVRight`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L508-L510
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L508-L510

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.splitVRight_congr {n n' : ℕ} (hn : VX n = VX n') :
    VX (splitVRight n) = VX (splitVRight n') := by sorry
