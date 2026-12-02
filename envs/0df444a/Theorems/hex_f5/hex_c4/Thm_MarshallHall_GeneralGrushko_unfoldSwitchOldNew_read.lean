-- Prove2me | Theorems.hex_f5.hex_c4.Thm_MarshallHall_GeneralGrushko_unfoldSwitchOldNew_read
-- name    : MarshallHall.GeneralGrushko.unfoldSwitchOldNew_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:23:26.877145+00:00
-- url     : https://prove2.me/theorems/f5c418fa-b5a3-5e1d-95df-bad74336aca5
-- title:
--   General Grushko: unfold Switch Old New read
-- statement:
--   The General Grushko construction uses the unfold Switch Old New read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L634-L647
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L634-L647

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

theorem MarshallHall.GeneralGrushko.unfoldSwitchOldNew_read
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    (@BinaryLabelling.pathRead G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver L e₀) (unfoldHasReverse L e₀)
      (unfoldLabelling L e₀) _ _ (unfoldSwitchOldNew L e₀)) = 1 := by sorry
