-- Prove2me | Theorems.hex_fd.hex_69.Thm_MarshallHall_GeneralGrushko_exists_nielsen_reduced
-- name    : MarshallHall.GeneralGrushko.exists_nielsen_reduced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:13:21.610537+00:00
-- url     : https://prove2.me/theorems/fd694e19-a92c-58ac-bea2-5427798ccdda
-- title:
--   General Grushko: exists nielsen reduced
-- statement:
--   The General Grushko construction uses the exists nielsen reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L1118-L1122
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L1118-L1122

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.exists_nielsen_reduced {n : ℕ} (x : Fin n → G ∗ H) :
    ∃ y, NielsenEquivalent x y ∧ NielsenReduced y ∧
      tupleFactorLength y = nielsenMinLength x := by sorry
