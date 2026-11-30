-- Prove2me | Theorems.hex_f2.hex_99.Thm_DensityHalesJewett_FiniteUnions_exists_minCanonical
-- name    : DensityHalesJewett.FiniteUnions.exists_minCanonical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:41:11.299741+00:00
-- url     : https://prove2.me/theorems/f299f596-5111-572e-bedf-ac7d4ddde5ef
-- title:
--   Finite Unions: exists min Canonical
-- statement:
--   Iterating the translated cube canonizes the colour of a union of blocks in terms of the least
--   block that it contains.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/FiniteUnions.lean#L80-L149
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/FiniteUnions.lean#L80-L149

module
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Definitions.hex_fc.hex_23.Def_DensityHalesJewett_FiniteUnions
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.FiniteUnions

theorem DensityHalesJewett.FiniteUnions.exists_minCanonical (C : Type*) [Finite C] (t : ℕ) :
    ∃ D : ℕ, ∀ d : Finset (Fin D) → C, ∃ E : Fin t → Finset (Fin D),
      (∀ i, (E i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
        ∃ f : Fin t → C, ∀ (J : Finset (Fin t)) (hJ : J.Nonempty),
          d (J.biUnion E) = f (J.min' hJ) := by sorry
