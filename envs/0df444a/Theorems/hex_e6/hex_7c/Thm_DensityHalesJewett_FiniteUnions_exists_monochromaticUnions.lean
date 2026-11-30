-- Prove2me | Theorems.hex_e6.hex_7c.Thm_DensityHalesJewett_FiniteUnions_exists_monochromaticUnions
-- name    : DensityHalesJewett.FiniteUnions.exists_monochromaticUnions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:41:13.682037+00:00
-- url     : https://prove2.me/theorems/e67c8193-68d2-41c2-9d91-bb829ee729ec
-- title:
--   Finite Unions: exists monochromatic Unions
-- statement:
--   The finite disjoint unions theorem: for every colouring of the subsets of a large enough
--   finite index set there are `m` pairwise disjoint nonempty blocks all of whose nonempty unions
--   receive the same colour.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/FiniteUnions.lean#L154-L179
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/FiniteUnions.lean#L154-L179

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

theorem DensityHalesJewett.FiniteUnions.exists_monochromaticUnions (C : Type*) [Finite C] (m : ℕ) :
    ∃ D : ℕ, ∀ d : Finset (Fin D) → C, ∃ E : Fin m → Finset (Fin D),
      (∀ i, (E i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
        ∃ c, ∀ J : Finset (Fin m), J.Nonempty → d (J.biUnion E) = c := by sorry
