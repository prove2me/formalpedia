-- Prove2me | Theorems.hex_e8.hex_86.Thm_MarshallHall_GeneralGrushko_foldAllArrowToDeletedEdge_injective
-- name    : MarshallHall.GeneralGrushko.foldAllArrowToDeletedEdge_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:17:54.371086+00:00
-- url     : https://prove2.me/theorems/e8869937-c494-5523-9682-aea14c63deea
-- title:
--   General Grushko: fold All Arrow To Deleted Edge injective
-- statement:
--   The General Grushko construction uses the fold All Arrow To Deleted Edge injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L404-L409
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L404-L409

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.foldAllArrowToDeletedEdge_injective {a b : V}
    (e₀ : AllArrow (V := V)) :
    Function.Injective (foldAllArrowToDeletedEdge (a := a) (b := b) e₀) := by sorry
