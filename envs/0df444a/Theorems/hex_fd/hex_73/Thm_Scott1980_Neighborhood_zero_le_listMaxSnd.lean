-- Prove2me | Theorems.hex_fd.hex_73.Thm_Scott1980_Neighborhood_zero_le_listMaxSnd
-- name    : Scott1980.Neighborhood.zero_le_listMaxSnd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:18:53.173249+00:00
-- url     : https://prove2.me/theorems/fd738795-164b-5b0e-8f0e-d7092e9a7ea7
-- title:
--   Neighborhood: zero le list Max Snd
-- statement:
--   The Neighborhood construction uses the zero le list Max Snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/UBisection2.lean#L155-L155
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/UBisection2.lean#L155-L155

import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Definitions.hex_de.hex_d3.Def_Scott1980_Neighborhood_Exercise812e
import Definitions.hex_b6.hex_d1.Def_Scott1980_Neighborhood_UBisection2
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.zero_le_listMaxSnd (L : List (ℚ × ℚ)) : 0 ≤ listMaxSnd L := by sorry
