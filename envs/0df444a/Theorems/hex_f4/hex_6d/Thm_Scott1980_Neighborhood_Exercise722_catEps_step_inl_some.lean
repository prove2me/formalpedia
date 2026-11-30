-- Prove2me | Theorems.hex_f4.hex_6d.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_some
-- name    : Scott1980.Neighborhood.Exercise722.catEps_step_inl_some
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:14:49.794233+00:00
-- url     : https://prove2.me/theorems/f46d680f-cc27-50a6-82e6-25a9e00866b5
-- title:
--   Exercise722: cat Eps step inl some
-- statement:
--   The Exercise722 construction uses the cat Eps step inl some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Cat.lean#L55-L56
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Cat.lean#L55-L56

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

theorem Scott1980.Neighborhood.Exercise722.catEps_step_inl_some (s : σ₁) (c : Bool) :
    (catEps M₁ M₂).step (inl s) (some c) = inl '' M₁.step s c := by sorry

attribute [defeq] Scott1980.Neighborhood.Exercise722.catEps_step_inl_some
