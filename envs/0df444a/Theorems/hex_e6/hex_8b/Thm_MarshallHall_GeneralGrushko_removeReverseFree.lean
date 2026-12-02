-- Prove2me | Theorems.hex_e6.hex_8b.Thm_MarshallHall_GeneralGrushko_removeReverseFree
-- name    : MarshallHall.GeneralGrushko.removeReverseFree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:26:22.80102+00:00
-- url     : https://prove2.me/theorems/e68b110b-6274-5868-a889-bf66101b84b8
-- title:
--   General Grushko: remove Reverse Free
-- statement:
--   The General Grushko construction uses the remove Reverse Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L246-L272
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L246-L272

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

theorem MarshallHall.GeneralGrushko.removeReverseFree {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    (hfree : ReverseFree (V := V)) :
    letI : Fintype (RemovedVertex v) := removedVertexFintype v
    letI : Quiver (RemovedVertex v) := removeQuiver e₀ ha hn
    letI : HasInvolutiveReverse (RemovedVertex v) :=
      removeHasReverse e₀ ha hn
    letI (x y : RemovedVertex v) :
        Fintype (@Quiver.Hom (RemovedVertex v)
          (removeQuiver e₀ ha hn) x y) :=
      removeQuiverHomFintype e₀ ha hn x y
    ReverseFree (V := RemovedVertex v) := by sorry
