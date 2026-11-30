-- Prove2me | Theorems.hex_f4.hex_95.Thm_Scott1980_Neighborhood_interFrom_subset
-- name    : Scott1980.Neighborhood.interFrom_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:11.186802+00:00
-- url     : https://prove2.me/theorems/f4957adf-94f7-5e9d-adf8-bd6bb4432dfd
-- title:
--   Neighborhood: inter From subset
-- statement:
--   The Neighborhood construction uses the inter From subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L250-L251
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L250-L251

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.interFrom_subset {A : Set α} {js : List ℕ} : interFrom P A js ⊆ A := by sorry
