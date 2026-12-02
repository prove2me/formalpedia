-- Prove2me | Theorems.hex_e4.hex_01.Thm_FiniteGraphFreeGroup_symmetrified_tree_set_card
-- name    : FiniteGraphFreeGroup.symmetrified_tree_set_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:00:02.918731+00:00
-- url     : https://prove2.me/theorems/e401631c-b424-581e-b887-1a3315360bb8
-- title:
--   Finite Graph Free Group: symmetrified tree set card
-- statement:
--   The Finite Graph Free Group construction uses the symmetrified tree set card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Proof.lean#L197-L202
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Proof.lean#L197-L202

import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open FiniteGraphFreeGroup
variable {V : Type u} [Quiver.{u} V]

theorem FiniteGraphFreeGroup.symmetrified_tree_set_card [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (T : WideSubquiver (Symmetrify V)) [Arborescence T] :
    Fintype.card (wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T) :
      Set (Quiver.Total V)) = Fintype.card V - 1 := by sorry
