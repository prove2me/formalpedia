-- Prove2me | Theorems.hex_e9.hex_0f.Thm_Scott1980_Neighborhood_prod_unit_isomorphic
-- name    : Scott1980.Neighborhood.prod_unit_isomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:02:11.171788+00:00
-- url     : https://prove2.me/theorems/e90f3673-8d7e-462f-8d1d-fbfcdb1f7ba9
-- title:
--   Neighborhood: prod unit isomorphic
-- statement:
--   The Neighborhood construction uses the prod unit isomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise315.lean#L134-L134
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise315.lean#L134-L134

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}

theorem Scott1980.Neighborhood.prod_unit_isomorphic : prod V₀ unitSys ≅ᴰ V₀ := by sorry
