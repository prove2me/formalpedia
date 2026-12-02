-- Prove2me | Theorems.hex_fa.hex_b0.Thm_MarshallHall_GeneralGrushko_unfoldVertex_card
-- name    : MarshallHall.GeneralGrushko.unfoldVertex_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:24:32.051346+00:00
-- url     : https://prove2.me/theorems/fab04999-0127-5775-93db-307933b5767e
-- title:
--   General Grushko: unfold Vertex card
-- statement:
--   The General Grushko construction uses the unfold Vertex card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L472-L483
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L472-L483

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.unfoldVertex_card (a : V) :
    Fintype.card (UnfoldVertex a) = Fintype.card V + 1 := by sorry
