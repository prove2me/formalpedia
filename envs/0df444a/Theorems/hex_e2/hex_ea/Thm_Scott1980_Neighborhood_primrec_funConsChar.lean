-- Prove2me | Theorems.hex_e2.hex_ea.Thm_Scott1980_Neighborhood_primrec_funConsChar
-- name    : Scott1980.Neighborhood.primrec_funConsChar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:27.744249+00:00
-- url     : https://prove2.me/theorems/e2ea56b6-27a5-5780-9796-be93f2d1e433
-- title:
--   Neighborhood: primrec fun Cons Char
-- statement:
--   The Neighborhood construction uses the primrec fun Cons Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L991-L1004
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L991-L1004

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)

theorem Scott1980.Neighborhood.primrec_funConsChar (fc0 fc1 : ℕ → ℕ) (hfc0p : Nat.Primrec fc0) (hfc1p : Nat.Primrec fc1) :
    Nat.Primrec (funConsChar P₀ P₁ fc0 fc1) := by sorry
