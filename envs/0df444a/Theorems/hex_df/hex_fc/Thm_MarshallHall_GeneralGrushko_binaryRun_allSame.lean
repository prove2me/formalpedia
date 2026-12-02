-- Prove2me | Theorems.hex_df.hex_fc.Thm_MarshallHall_GeneralGrushko_binaryRun_allSame
-- name    : MarshallHall.GeneralGrushko.binaryRun_allSame
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:09:40.782323+00:00
-- url     : https://prove2.me/theorems/dffc65ee-9103-5f4e-8957-1ace75e0cfe0
-- title:
--   General Grushko: binary Run all Same
-- statement:
--   The General Grushko construction uses the binary Run all Same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L60-L71
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L60-L71

import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Mathlib.Data.List.SplitBy
import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.binaryRun_allSame {v : List (Sum G H)} (hv : v ≠ [])
    (hc : v.IsChain (fun a b => binarySumIndex (G := G) (H := H) a =
      binarySumIndex (G := G) (H := H) b)) :
    ∀ a ∈ v, binarySumIndex (G := G) (H := H) a =
      binarySumIndex (G := G) (H := H) (v.head hv) := by sorry
