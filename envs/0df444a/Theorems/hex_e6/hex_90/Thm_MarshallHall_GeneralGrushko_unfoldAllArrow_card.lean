-- Prove2me | Theorems.hex_e6.hex_90.Thm_MarshallHall_GeneralGrushko_unfoldAllArrow_card
-- name    : MarshallHall.GeneralGrushko.unfoldAllArrow_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:24:31.886494+00:00
-- url     : https://prove2.me/theorems/e6903c39-9749-5f7c-ab80-6e31878324d7
-- title:
--   General Grushko: unfold All Arrow card
-- statement:
--   The General Grushko construction uses the unfold All Arrow card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L463-L470
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L463-L470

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

theorem MarshallHall.GeneralGrushko.unfoldAllArrow_card
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    Fintype.card (@AllArrow (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)) =
      Fintype.card (AllArrow (V := V)) + 2 := by sorry
