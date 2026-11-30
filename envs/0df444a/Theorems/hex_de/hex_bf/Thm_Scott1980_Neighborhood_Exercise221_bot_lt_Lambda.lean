-- Prove2me | Theorems.hex_de.hex_bf.Thm_Scott1980_Neighborhood_Exercise221_bot_lt_Lambda
-- name    : Scott1980.Neighborhood.Exercise221.bot_lt_Lambda
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:34:07.429799+00:00
-- url     : https://prove2.me/theorems/debfc448-c674-4de8-a82d-09ff2c984618
-- title:
--   Exercise221: bot lt Lambda
-- statement:
--   **`⊥ ⊏ Λ`.** The undefined sequence `⊥ = ↑Δ` is strictly below the total empty sequence
--   `Λ = ↑{[]}`: they are distinct because `⊥` contains only `Δ`, whereas `Λ` contains `{[]} ≠ Δ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise221.lean#L178-L186
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise221.lean#L178-L186

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_c6.hex_c6.Def_Scott1980_Neighborhood_Exercise221
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise221
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Exercise221.bot_lt_Lambda : C.bot < Lambda := by sorry
