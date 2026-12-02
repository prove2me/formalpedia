-- Prove2me | Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
-- name    : MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:56:34.956592+00:00
-- url     : https://prove2.me/theorems/ef0e1338-e9f9-53f7-9075-4bf9f359d01d
-- title:
--   General Grushko: factor Word Length eq zero iff
-- statement:
--   The General Grushko construction uses the factor Word Length eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGeneral.lean#L503-L516
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGeneral.lean#L503-L516

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
set_option autoImplicit true
open Function Set
open Monoid.Coprod
noncomputable section
open MarshallHall
variable {G H : Type*} [Group G] [Group H]
open MarshallHall.GeneralGrushko

theorem MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff {x : G ∗ H} :
    factorWordLength x = 0 ↔ x = 1 := by sorry
