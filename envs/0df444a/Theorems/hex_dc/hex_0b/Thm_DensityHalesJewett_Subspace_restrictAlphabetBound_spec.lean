-- Prove2me | Theorems.hex_dc.hex_0b.Thm_DensityHalesJewett_Subspace_restrictAlphabetBound_spec
-- name    : DensityHalesJewett.Subspace.restrictAlphabetBound_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:43:52.636051+00:00
-- url     : https://prove2.me/theorems/dc0bf2ac-c761-569d-873c-cd04e9032c8a
-- title:
--   Subspace: restrict Alphabet Bound spec
-- statement:
--   The Subspace construction uses the restrict Alphabet Bound spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/UniformFibers.lean#L710-L718
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/UniformFibers.lean#L710-L718

module
public import Definitions.hex_3f.hex_1a.Def_DensityHalesJewett_GrahamRothschild
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.Subspace

theorem DensityHalesJewett.Subspace.restrictAlphabetBound_spec {k : ℕ} (hDHJ : HasDensityHJ k)
    (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : restrictAlphabetBound k m δ ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) (hA : δ * (k + 1 : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      restrictAlphabet V Fin.castSuccEmb ⊆ A := by sorry
