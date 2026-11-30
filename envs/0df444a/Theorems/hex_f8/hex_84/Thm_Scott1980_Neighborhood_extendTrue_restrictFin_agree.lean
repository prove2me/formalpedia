-- Prove2me | Theorems.hex_f8.hex_84.Thm_Scott1980_Neighborhood_extendTrue_restrictFin_agree
-- name    : Scott1980.Neighborhood.extendTrue_restrictFin_agree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:49.281699+00:00
-- url     : https://prove2.me/theorems/f8849918-0f54-5730-9d37-6fc622cb0bba
-- title:
--   Neighborhood: extend True restrict Fin agree
-- statement:
--   The Neighborhood construction uses the extend True restrict Fin agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L378-L379
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L378-L379

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hsplit : SplitSpec split)
include hΔ hsplit
omit hΔ hsplit

theorem Scott1980.Neighborhood.extendTrue_restrictFin_agree (δ : ℕ → Bool) (n i : ℕ) (hi : i < n) :
    extendTrue (restrictFin δ n) i = δ i := by sorry
