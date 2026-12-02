-- Prove2me | Theorems.hex_fa.hex_06.Thm_MarshallHall_GeneralGrushko_factorWordProd_binaryReducedLetters
-- name    : MarshallHall.GeneralGrushko.factorWordProd_binaryReducedLetters
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:07:43.225643+00:00
-- url     : https://prove2.me/theorems/fa06ce86-2712-5e87-9d71-02061e714a91
-- title:
--   General Grushko: factor Word Prod binary Reduced Letters
-- statement:
--   The General Grushko construction uses the factor Word Prod binary Reduced Letters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L326-L343
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L326-L343

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.factorWordProd_binaryReducedLetters (x : G ∗ H) :
    factorWordProd (binaryReducedLetters (G := G) (H := H) x) = x := by sorry
