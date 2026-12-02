-- Prove2me | Theorems.hex_f2.hex_ad.Thm_MarshallHall_GeneralGrushko_removeEdgePath_read
-- name    : MarshallHall.GeneralGrushko.removeEdgePath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:23:55.868646+00:00
-- url     : https://prove2.me/theorems/f2ad3730-063f-54ac-bca4-0e7ca5c492fc
-- title:
--   General Grushko: remove Edge Path read
-- statement:
--   The General Grushko construction uses the remove Edge Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L716-L811
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L716-L811

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.removeEdgePath_read {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    {x y : V} (e : x ⟶ y) :
    (@BinaryLabelling.pathRead G H (RemovedVertex v) _ _
      (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
      (removeLabelling L e₀ ha hn color hmono) _ _
      (removeEdgePath e₀ ha hn e)) =
      (removePotential (v := v) L e₀ color x)⁻¹ *
        separatedMap (L.label e) *
        removePotential (v := v) L e₀ color y := by sorry
