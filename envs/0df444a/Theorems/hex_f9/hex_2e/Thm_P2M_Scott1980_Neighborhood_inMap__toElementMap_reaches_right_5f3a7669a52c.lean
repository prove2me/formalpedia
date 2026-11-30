-- Prove2me | Theorems.hex_f9.hex_2e.Thm_P2M_Scott1980_Neighborhood_inMap__toElementMap_reaches_right_5f3a7669a52c
-- name    : P2M_Scott1980_Neighborhood_inMap__toElementMap_reaches_right_5f3a7669a52c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:31:53.579797+00:00
-- url     : https://prove2.me/theorems/f92e5fa5-58b4-5ecb-a260-acdc27843bde
-- title:
--   P2 M Scott1980 Neighborhood in Map  to Element Map reaches right 5f3a7669a52c: P2 M Scott1980 Neighborhood in Map  to Element Map reaches right 5f3a7669a52c
-- statement:
--   The image of `in₁` always reaches the right copy.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L238-L242
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L238-L242

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem P2M_Scott1980_Neighborhood_inMap__toElementMap_reaches_right_5f3a7669a52c {γ δ} {V₀ : NeighborhoodSystem γ} {V₁ : NeighborhoodSystem δ}
    {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty} (v : V₁.Element) :
    ∃ Y, V₁.mem Y ∧ ((inMap₁ (h₀ := h₀) (h₁ := h₁)).toElementMap v).mem (inj₁ Y) := by sorry

alias «Scott1980».«Neighborhood».«inMap₁_toElementMap_reaches_right» := P2M_Scott1980_Neighborhood_inMap__toElementMap_reaches_right_5f3a7669a52c
