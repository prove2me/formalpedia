-- Prove2me | Theorems.hex_fe.hex_58.Thm_Scott1980_Neighborhood_atomU_succ_subset
-- name    : Scott1980.Neighborhood.atomU_succ_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:01:31.950126+00:00
-- url     : https://prove2.me/theorems/fe58c39e-0f3d-57c7-85c3-f87f42d46806
-- title:
--   Neighborhood: atom U succ subset
-- statement:
--   Corollary of `atomU_invariant`, extracted for reuse: `atomU` only shrinks as `n` grows.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L351-L357
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L351-L357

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

theorem Scott1980.Neighborhood.atomU_succ_subset (δ : ℕ → Bool) (n : ℕ) :
    atomU split X Δ δ (n + 1) ⊆ atomU split X Δ δ n := by sorry
