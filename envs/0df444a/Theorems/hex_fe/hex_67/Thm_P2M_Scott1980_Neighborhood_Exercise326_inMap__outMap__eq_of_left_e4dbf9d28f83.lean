-- Prove2me | Theorems.hex_fe.hex_67.Thm_P2M_Scott1980_Neighborhood_Exercise326_inMap__outMap__eq_of_left_e4dbf9d28f83
-- name    : P2M_Scott1980_Neighborhood_Exercise326_inMap__outMap__eq_of_left_e4dbf9d28f83
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:27:57.837341+00:00
-- url     : https://prove2.me/theorems/fe67fa61-68d7-5822-b5bf-f21f4d78dbdc
-- title:
--   P2 M Scott1980 Neighborhood Exercise326 in Map  out Map  eq of left e4dbf9d28f83: P2 M Scott1980 Neighborhood Exercise326 in Map  out Map  eq of left e4dbf9d28f83
-- statement:
--   On a "left" element (one reaching into the left copy), the round-trip `in₀ ∘ out₀` is the
--   identity.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326Sum.lean#L251-L281
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326Sum.lean#L251-L281

import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise326
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}

theorem P2M_Scott1980_Neighborhood_Exercise326_inMap__outMap__eq_of_left_e4dbf9d28f83 {x : (sum V₀ V₁ h₀ h₁).Element}
    (hL : ∃ X, V₀.mem X ∧ x.mem (inj₀ X)) :
    (inMap₀ (h₀ := h₀) (h₁ := h₁)).toElementMap ((outMap₀ (h₀ := h₀) (h₁ := h₁)).toElementMap x) = x := by sorry

alias «Scott1980».«Neighborhood».«Exercise326».«inMap₀_outMap₀_eq_of_left» := P2M_Scott1980_Neighborhood_Exercise326_inMap__outMap__eq_of_left_e4dbf9d28f83
