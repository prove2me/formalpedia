-- Prove2me | Theorems.hex_e8.hex_20.Thm_Scott1980_Neighborhood_rel_interYs
-- name    : Scott1980.Neighborhood.rel_interYs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:48:36.67545+00:00
-- url     : https://prove2.me/theorems/e82036f9-b6d4-51fc-b73d-6b8c686bb12d
-- title:
--   Neighborhood: rel inter Ys
-- statement:
--   The relation `X f Y` holds for `f` in the neighbourhood `stepFun L` at the master output, and
--   more importantly `f` relates `X` to the whole intersection `interYs Δ₁ L X` (finite intersectivity
--   over the relevant outputs). The case split deciding `X ⊆ Xᵢ` is a documented classical step.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L384-L405
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L384-L405

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.rel_interYs {L : List (Set α × Set β)} {f : ApproximableMap V₀ V₁} (hf : f ∈ stepFun L)
    {X : Set α} (hX : V₀.mem X) : f.rel X (interYs V₁.master L X) := by sorry
