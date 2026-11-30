-- Prove2me | Theorems.hex_dd.hex_a3.Thm_DensityHalesJewett_Canonization_exists_canonical_of_le
-- name    : DensityHalesJewett.Canonization.exists_canonical_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:43:24.792696+00:00
-- url     : https://prove2.me/theorems/dda37d10-29bb-44b7-a567-3d04ccd0d9f6
-- title:
--   Canonization: exists canonical of le
-- statement:
--   Support canonization holds in every ambient dimension beyond the one it produces.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Canonization.lean#L181-L192
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Canonization.lean#L181-L192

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

theorem DensityHalesJewett.Canonization.exists_canonical_of_le (α : Type*) [Finite α] [Nonempty α] (C : Type*) [Finite C] (ℓ : ℕ) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ χ : (Fin n → Option α) → C,
      ∃ V : Combinatorics.Subspace (Fin ℓ) α (Fin n),
        ∀ x y : Fin ℓ → Option α, SameSupport x y → χ (wordMap V x) = χ (wordMap V y) := by sorry
