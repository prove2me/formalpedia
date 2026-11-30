-- Prove2me | Theorems.hex_e8.hex_95.Thm_Scott1980_Neighborhood_leastMap_toElementMap_le_of_ub
-- name    : Scott1980.Neighborhood.leastMap_toElementMap_le_of_ub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:10:09.902705+00:00
-- url     : https://prove2.me/theorems/e895c0b5-c671-47ec-a0cb-fe104ff19a31
-- title:
--   Neighborhood: least Map to Element Map le of ub
-- statement:
--   `f₀(x)` is a *lower* bound of the upper bounds: any upper bound `z` of the active values
--   dominates `f₀(x)`. (Uses that `z` then contains `⋂{Yᵢ ∣ X ⊆ Xᵢ}`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise328.lean#L88-L100
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise328.lean#L88-L100

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_24.hex_e0.Def_Scott1980_Neighborhood_Exercise328
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.leastMap_toElementMap_le_of_ub {L : List (Set α × Set β)}
    (hL : ∀ p ∈ L, V₀.mem p.1 ∧ V₁.mem p.2)
    (hcons : ∀ {X}, V₀.mem X → V₁.mem (interYs V₁.master L X)) {x : V₀.Element} {z : V₁.Element}
    (hz : ∀ w ∈ leastMapVals L hL x, w ≤ z) :
    (leastMap L hL hcons).toElementMap x ≤ z := by sorry
