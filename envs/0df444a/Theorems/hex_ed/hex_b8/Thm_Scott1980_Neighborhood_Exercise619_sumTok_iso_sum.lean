-- Prove2me | Theorems.hex_ed.hex_b8.Thm_Scott1980_Neighborhood_Exercise619_sumTok_iso_sum
-- name    : Scott1980.Neighborhood.Exercise619.sumTok_iso_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:13:11.839162+00:00
-- url     : https://prove2.me/theorems/edb8e8b5-eaad-5a48-b37f-7ce89577decd
-- title:
--   Exercise619: sum Tok iso sum
-- statement:
--   **Exercise 6.19 — *"Are these correct up to isomorphism?"* (sum).** Scott's uniform
--   `{0,1}*`-presentation `𝒟₀ + 𝒟₁` is isomorphic, as a domain, to the abstract separated sum of
--   Exercise 3.18.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619.lean#L395-L395
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619.lean#L395-L395

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example62 ExampleB
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}

theorem Scott1980.Neighborhood.Exercise619.sumTok_iso_sum : sumTok D₀ D₁ h₀ h₁ ≅ᴰ sum D₀ D₁ h₀ h₁ := by sorry
