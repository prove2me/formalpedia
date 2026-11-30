-- Prove2me | Theorems.hex_f6.hex_35.Thm_Scott1980_Neighborhood_Exercise722_catEps_accept
-- name    : Scott1980.Neighborhood.Exercise722.catEps_accept
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:18:28.688919+00:00
-- url     : https://prove2.me/theorems/f6353689-45ca-5d07-a06e-161857964b1b
-- title:
--   Exercise722: cat Eps accept
-- statement:
--   The Exercise722 construction uses the cat Eps accept property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Cat.lean#L64-L64
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Cat.lean#L64-L64

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.EpsilonNFA
import Definitions.hex_97.hex_77.Def_Scott1980_Neighborhood_Exercise722Cat
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
variable {σ₁ σ₂ : Type}
variable (M₁ : NFA Bool σ₁) (M₂ : NFA Bool σ₂)

theorem Scott1980.Neighborhood.Exercise722.catEps_accept : (catEps M₁ M₂).accept = inr '' M₂.accept := by sorry

attribute [defeq] Scott1980.Neighborhood.Exercise722.catEps_accept
