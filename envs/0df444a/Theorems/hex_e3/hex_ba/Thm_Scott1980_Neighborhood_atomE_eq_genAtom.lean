-- Prove2me | Theorems.hex_e3.hex_ba.Thm_Scott1980_Neighborhood_atomE_eq_genAtom
-- name    : Scott1980.Neighborhood.atomE_eq_genAtom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:42.781816+00:00
-- url     : https://prove2.me/theorems/e3bae447-034e-5028-b714-ce423270a4a4
-- title:
--   Neighborhood: atom E eq gen Atom
-- statement:
--   **`atomE` coincides with the generic atom construction on `YseqE`/`E.master`**, generalizing
--   `atomU_eq_genAtom`. Lets every later argument treat `atomE` and `genAtom` uniformly (in particular,
--   `genAtom_forward`/`genAtom_self` — proved once, generically, in `Theorem88.lean` — apply verbatim
--   to the `E`-side atoms too).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L281-L285
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L281-L285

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

theorem Scott1980.Neighborhood.atomE_eq_genAtom (δ : ℕ → Bool) :
    ∀ n, atomE E split X Δ δ n = genAtom (YseqE E split X Δ) E.master δ n
  := by sorry
