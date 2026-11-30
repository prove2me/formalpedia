-- Prove2me | Theorems.hex_df.hex_39.Thm_Combinatorics_ArithmeticProgression_card_gridIncidences_lower_bound
-- name    : Combinatorics.ArithmeticProgression.card_gridIncidences_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:02:24.69089+00:00
-- url     : https://prove2.me/theorems/df39019e-43bd-56a7-bd1b-288a236b5200
-- title:
--   Arithmetic Progression: card grid Incidences lower bound
-- statement:
--   The Arithmetic Progression construction uses the card grid Incidences lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Varnavides.lean#L83-L138
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Varnavides.lean#L83-L138

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics Combinatorics.ArithmeticProgression

theorem Combinatorics.ArithmeticProgression.card_gridIncidences_lower_bound (m n D W : ℕ) (hW : m * D ≤ W)
    (A : Finset ℕ) (hAn : A ⊆ range n) :
    #(A ∩ Icc W (n - W)) * D * m ≤ #(gridIncidences m n D A) := by sorry
