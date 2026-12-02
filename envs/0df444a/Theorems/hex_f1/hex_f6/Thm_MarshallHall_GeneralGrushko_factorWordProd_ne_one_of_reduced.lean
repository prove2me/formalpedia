-- Prove2me | Theorems.hex_f1.hex_f6.Thm_MarshallHall_GeneralGrushko_factorWordProd_ne_one_of_reduced
-- name    : MarshallHall.GeneralGrushko.factorWordProd_ne_one_of_reduced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:08:09.381195+00:00
-- url     : https://prove2.me/theorems/f1f6a51c-d8f8-504d-afc0-a815c669b174
-- title:
--   General Grushko: factor Word Prod ne one of reduced
-- statement:
--   The General Grushko construction uses the factor Word Prod ne one of reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L771-L786
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L771-L786

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.factorWordProd_ne_one_of_reduced {u : List (Sum G H)}
    (hne : ∀ a ∈ u, a ≠ Sum.inl 1 ∧ a ≠ Sum.inr 1)
    (hchain : u.IsChain (fun a b =>
      binarySumIndex (G := G) (H := H) a ≠
        binarySumIndex (G := G) (H := H) b))
    (hpos : u ≠ []) :
    factorWordProd u ≠ 1 := by sorry
