-- Prove2me | Theorems.hex_ff.hex_15.Thm_GraphCoveringTheory_schreier_index_formula_proved
-- name    : GraphCoveringTheory.schreier_index_formula_proved
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:04:21.940736+00:00
-- url     : https://prove2.me/theorems/ff1526c4-3080-5b82-9f18-d52379d55ab7
-- title:
--   Graph Covering Theory: schreier index formula proved
-- statement:
--   The Graph Covering Theory construction uses the schreier index formula proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/IndexFormula.lean#L350-L357
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/IndexFormula.lean#L350-L357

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

theorem GraphCoveringTheory.schreier_index_formula_proved (n : ℕ)
    (H : Subgroup (FreeGroup (Fin n))) [H.FiniteIndex] (hn : 0 < n) :
    Nonempty (H ≃* FreeGroup (Fin (1 + H.index * (n - 1)))) := by sorry
