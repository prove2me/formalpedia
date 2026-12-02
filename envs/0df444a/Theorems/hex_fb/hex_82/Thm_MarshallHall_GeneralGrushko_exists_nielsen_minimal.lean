-- Prove2me | Theorems.hex_fb.hex_82.Thm_MarshallHall_GeneralGrushko_exists_nielsen_minimal
-- name    : MarshallHall.GeneralGrushko.exists_nielsen_minimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:08:14.991897+00:00
-- url     : https://prove2.me/theorems/fb8266ca-1f65-5d9a-9847-b58cfb27be8a
-- title:
--   General Grushko: exists nielsen minimal
-- statement:
--   The General Grushko construction uses the exists nielsen minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L872-L887
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L872-L887

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.exists_nielsen_minimal {n : ℕ} (x : Fin n → G ∗ H) :
    ∃ y, NielsenEquivalent x y ∧ NielsenMinimal y ∧
      tupleFactorLength y = nielsenMinLength x := by sorry
