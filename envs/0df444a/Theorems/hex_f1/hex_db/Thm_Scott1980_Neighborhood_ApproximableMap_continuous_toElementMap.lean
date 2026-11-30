-- Prove2me | Theorems.hex_f1.hex_db.Thm_Scott1980_Neighborhood_ApproximableMap_continuous_toElementMap
-- name    : Scott1980.Neighborhood.ApproximableMap.continuous_toElementMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:23:15.060712+00:00
-- url     : https://prove2.me/theorems/f1dbcc3d-f58a-5687-9ebe-111cea000bbe
-- title:
--   Approximable Map: continuous to Element Map
-- statement:
--   **Exercise 2.13 (forward).** The elementwise function of an approximable mapping is continuous.
--   For an open `U` and `x` with `f(x) ∈ U`, openness gives `Y` with `Y ∈ f(x)` and `[Y] ⊆ U`; unfolding
--   `Y ∈ f(x)` produces `X ∈ x` with `X f Y`; then `[X] ⊆ f⁻¹U`, since any `x' ∈ [X]` has `Y ∈ f(x')`
--   (via `X f Y`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise213.lean#L53-L61
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise213.lean#L53-L61

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
universe u
variable {α : Type u} {β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.continuous_toElementMap (f : ApproximableMap V₀ V₁) :
    Continuous (fun x => f.toElementMap x) := by sorry
