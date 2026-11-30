-- Prove2me | Theorems.hex_e1.hex_ae.Thm_Scott1980_Neighborhood_paired_proj
-- name    : Scott1980.Neighborhood.paired_proj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:41:11.138795+00:00
-- url     : https://prove2.me/theorems/e1aef4e3-028d-54e7-81be-1fbeb4727c4d
-- title:
--   Neighborhood: paired proj
-- statement:
--   **Proposition 3.4(iii) (Scott 1981, PRG-19).** `h = ⟨p₀ ∘ h, p₁ ∘ h⟩`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Product.lean#L437-L442
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Product.lean#L437-L442

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {V₂ : NeighborhoodSystem γ}
open ApproximableMap

theorem Scott1980.Neighborhood.paired_proj (h : ApproximableMap V₂ (prod V₀ V₁)) :
    paired ((proj₀ V₀ V₁).comp h) ((proj₁ V₀ V₁).comp h) = h := by sorry
