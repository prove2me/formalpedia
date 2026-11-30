-- Prove2me | Theorems.hex_f7.hex_46.Thm_Scott1980_Neighborhood_funSpace_congr
-- name    : Scott1980.Neighborhood.funSpace_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:48:11.565143+00:00
-- url     : https://prove2.me/theorems/f7469bdc-5bf8-54fc-9afe-9bd37e991c71
-- title:
--   Neighborhood: fun Space congr
-- statement:
--   **`funSpace` is a congruence for `≅ᴰ`.** `𝒟₀ ≅ᴰ 𝒟₀'`, `𝒟₁ ≅ᴰ 𝒟₁'` `⟹`
--   `(𝒟₀ → 𝒟₁) ≅ᴰ (𝒟₀' → 𝒟₁')`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Congr.lean#L101-L103
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Congr.lean#L101-L103

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_ca.hex_8b.Def_Scott1980_Neighborhood_Exercise324
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_b8.hex_86.Def_Scott1980_Neighborhood_Exercise825Congr
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}

theorem Scott1980.Neighborhood.funSpace_congr (h0 : V₀ ≅ᴰ V₀') (h1 : V₁ ≅ᴰ V₁') :
    funSpace V₀ V₁ ≅ᴰ funSpace V₀' V₁' := by sorry
