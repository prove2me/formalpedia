-- Prove2me | Theorems.hex_ee.hex_d3.Thm_GraphCoveringTheory_schreier_basis_fintype
-- name    : GraphCoveringTheory.schreier_basis_fintype
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:04:08.27489+00:00
-- url     : https://prove2.me/theorems/eed38f38-5e53-5f1f-9ff6-7125172e501a
-- title:
--   Graph Covering Theory: schreier basis fintype
-- statement:
--   The Graph Covering Theory construction uses the schreier basis fintype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/IndexFormula.lean#L207-L304
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/IndexFormula.lean#L207-L304

import Definitions.hex_d3.hex_fd.Def_GraphCoveringTheory_SchreierCover
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.Tactic
import Definitions.hex_db.hex_51.Def_GraphCoveringTheory_IndexFormula
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open GraphCoveringTheory

theorem GraphCoveringTheory.schreier_basis_fintype (α : Type u) [Fintype α]
    (H : Subgroup (FreeGroup α)) [H.FiniteIndex] :
    Nonempty (FreeGroupBasis
      (Fin (H.index * Fintype.card α + 1 - H.index)) H) := by sorry
