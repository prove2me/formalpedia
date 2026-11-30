-- Prove2me | Theorems.hex_e5.hex_6f.Thm_Scott1980_Neighborhood_split_fst_eq_inter_Yseq
-- name    : Scott1980.Neighborhood.split_fst_eq_inter_Yseq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:30:11.337055+00:00
-- url     : https://prove2.me/theorems/e56f9e09-ff91-55e6-ae89-26a9ed7673b0
-- title:
--   Neighborhood: split fst eq inter Yseq
-- statement:
--   **The "I-formula"**: the "+"-piece chosen when splitting the depth-`n` atom for `δ` against
--   `X n` is *exactly* the intersection of that atom with `Yseq n` — recovering, after the fact, a
--   closed-form description of the choice made by `split`. This is where pairwise disjointness
--   (`atomU_invariant`'s third clause) is essential: it rules out any *other* depth-`n` atom (from a
--   different, non-agreeing `δ`) contributing a point to `Yseq n` that isn't already forced into this
--   one.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L397-L438
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L397-L438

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

theorem Scott1980.Neighborhood.split_fst_eq_inter_Yseq (δ : ℕ → Bool) (n : ℕ) :
    (split (genAtom X Δ δ n) (atomU split X Δ δ n) (X n)).1 =
      atomU split X Δ δ n ∩ Yseq split X Δ n := by sorry
