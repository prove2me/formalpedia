-- Prove2me | Theorems.hex_f1.hex_be.Thm_MarshallHall_GeneralGrushko_rank_coprodI_freeGroup
-- name    : MarshallHall.GeneralGrushko.rank_coprodI_freeGroup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:57:21.458458+00:00
-- url     : https://prove2.me/theorems/f1be8c27-e68b-5adf-ba0f-279b07955f61
-- title:
--   General Grushko: rank coprod I free Group
-- statement:
--   Grushko rank additivity for a finite indexed free product of finite-rank
--   free groups.  The arbitrary-factor theorem still requires the separate
--   generator-reduction theorem above; this result is the fully formalized free
--   factor subcase.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGeneral.lean#L424-L430
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGeneral.lean#L424-L430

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

theorem MarshallHall.GeneralGrushko.rank_coprodI_freeGroup {ι : Type*} [Fintype ι] (α : ι → Type*)
    [∀ i, Fintype (α i)] :
    Group.rank (Monoid.CoprodI (fun i => FreeGroup (α i))) =
      ∑ i, Fintype.card (α i) := by sorry
