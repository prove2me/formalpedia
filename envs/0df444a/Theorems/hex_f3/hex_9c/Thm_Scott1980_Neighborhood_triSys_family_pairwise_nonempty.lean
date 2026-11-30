-- Prove2me | Theorems.hex_f3.hex_9c.Thm_Scott1980_Neighborhood_triSys_family_pairwise_nonempty
-- name    : Scott1980.Neighborhood.triSys.family_pairwise_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:20:00.090433+00:00
-- url     : https://prove2.me/theorems/f39c6a0a-26ab-5c16-b244-29524e70ba61
-- title:
--   tri Sys: family pairwise nonempty
-- statement:
--   Every pair of members of `family` has non-empty intersection, hence (in the all-non-empty
--   system `triSys`) every pair is consistent.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L188-L201
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L188-L201

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.triSys

theorem Scott1980.Neighborhood.triSys.family_pairwise_nonempty :
    ∀ X ∈ family, ∀ Y ∈ family, (X ∩ Y).Nonempty := by sorry
