-- Prove2me | Theorems.hex_ff.hex_00.Thm_Scott1980_Neighborhood_leastStep_le
-- name    : Scott1980.Neighborhood.leastStep_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:37:00.101777+00:00
-- url     : https://prove2.me/theorems/ff00778b-1303-5b16-8226-6610581b1a3e
-- title:
--   Neighborhood: least Step le
-- statement:
--   The Neighborhood construction uses the least Step le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise321.lean#L83-L86
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise321.lean#L83-L86

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_69.hex_d1.Def_Scott1980_Neighborhood_Exercise321
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.leastStep_le {Y : Set α} {Z : Set β} (hY : V₀.mem Y) (hZ : V₁.mem Z)
    {f : ApproximableMap V₀ V₁} (hf : f ∈ step Y Z) : leastStep Y Z hY hZ ≤ f := by sorry
