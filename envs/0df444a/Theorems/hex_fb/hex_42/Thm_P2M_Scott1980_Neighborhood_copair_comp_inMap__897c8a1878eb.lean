-- Prove2me | Theorems.hex_fb.hex_42.Thm_P2M_Scott1980_Neighborhood_copair_comp_inMap__897c8a1878eb
-- name    : P2M_Scott1980_Neighborhood_copair_comp_inMap__897c8a1878eb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:38:01.627916+00:00
-- url     : https://prove2.me/theorems/fb42a5ba-6963-5d71-ac8a-16c3ca803cc4
-- title:
--   P2 M Scott1980 Neighborhood copair comp in Map  897c8a1878eb: P2 M Scott1980 Neighborhood copair comp in Map  897c8a1878eb
-- statement:
--   **Exercise 3.24(iv) (Scott 1981, PRG-19).** `[a, b] ∘ in₁ = b`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise324Distrib.lean#L121-L134
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise324Distrib.lean#L121-L134

import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_f6.hex_fa.Def_Scott1980_Neighborhood_Exercise324Distrib
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}

theorem P2M_Scott1980_Neighborhood_copair_comp_inMap__897c8a1878eb (a : ApproximableMap V₀ V₂) (b : ApproximableMap V₁ V₂) :
    (copair (h₀ := h₀) (h₁ := h₁) a b).comp inMap₁ = b := by sorry

alias «Scott1980».«Neighborhood».«copair_comp_inMap₁» := P2M_Scott1980_Neighborhood_copair_comp_inMap__897c8a1878eb
