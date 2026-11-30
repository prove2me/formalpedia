-- Prove2me | Theorems.hex_ec.hex_2e.Thm_DensityHalesJewett_Canonization_exists_canonical
-- name    : DensityHalesJewett.Canonization.exists_canonical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:43:19.549112+00:00
-- url     : https://prove2.me/theorems/ec2e87be-1553-5b46-9ddc-9cd2663529b4
-- title:
--   Canonization: exists canonical
-- statement:
--   **Support canonization**: in a large enough cube every colouring of words over `Option α`
--   admits an `ℓ`-dimensional subspace on which the colour of a substituted word depends only on its
--   support.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Canonization.lean#L160-L178
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Canonization.lean#L160-L178

module
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
public import Mathlib.Data.Finite.Prod
public import Mathlib.Data.Finite.Sum
public import Definitions.hex_66.hex_ac.Def_DensityHalesJewett_Canonization
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.Canonization
variable {α : Type*}
open Subspace

theorem DensityHalesJewett.Canonization.exists_canonical (α : Type*) [Finite α] (C : Type*) [Finite C] (ℓ : ℕ) :
    ∃ N : ℕ, ∀ χ : (Fin N → Option α) → C,
      ∃ V : Combinatorics.Subspace (Fin ℓ) α (Fin N),
        ∀ x y : Fin ℓ → Option α, SameSupport x y → χ (wordMap V x) = χ (wordMap V y) := by sorry
