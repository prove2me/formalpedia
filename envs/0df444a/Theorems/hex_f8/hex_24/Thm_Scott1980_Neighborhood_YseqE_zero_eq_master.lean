-- Prove2me | Theorems.hex_f8.hex_24.Thm_Scott1980_Neighborhood_YseqE_zero_eq_master
-- name    : Scott1980.Neighborhood.YseqE_zero_eq_master
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:51:11.24374+00:00
-- url     : https://prove2.me/theorems/f824e897-0079-5ae2-98e7-4e11172850d4
-- title:
--   Neighborhood: Yseq E zero eq master
-- statement:
--   **`YseqE E split X Δ 0 = E.master` whenever `X 0 = Δ`** (Scott's convention `X₀ = Δ`). Mirrors
--   `Yseq_zero_eq_master`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L439-L458
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L439-L458

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_fa.hex_43.Def_Scott1980_Neighborhood_Exercise812cYseq
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α γ : Type*}
variable (E : NeighborhoodSystem γ) (split : Set α → Set γ → Set α → Set γ × Set γ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hEmne : E.master.Nonempty) (hsplit : SplitSpec' E split)
include hΔ hEmne hsplit

theorem Scott1980.Neighborhood.YseqE_zero_eq_master (h0 : X 0 = Δ) : YseqE E split X Δ 0 = E.master := by sorry
