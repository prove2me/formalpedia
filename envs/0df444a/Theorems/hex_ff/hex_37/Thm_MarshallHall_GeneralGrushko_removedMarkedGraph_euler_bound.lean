-- Prove2me | Theorems.hex_ff.hex_37.Thm_MarshallHall_GeneralGrushko_removedMarkedGraph_euler_bound
-- name    : MarshallHall.GeneralGrushko.removedMarkedGraph_euler_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:27:01.538145+00:00
-- url     : https://prove2.me/theorems/ff37f3ee-775b-5f57-9a5d-abb2d168219e
-- title:
--   General Grushko: removed Marked Graph euler bound
-- statement:
--   The General Grushko construction uses the removed Marked Graph euler bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L1154-L1188
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L1154-L1188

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

theorem MarshallHall.GeneralGrushko.removedMarkedGraph_euler_bound {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {v : V} (hbase : M.base ≠ v)
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (hfree : ReverseFree (V := V))
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1)) :
    letI : Fintype (RemovedVertex v) := removedVertexFintype v
    letI : Quiver (RemovedVertex v) := removeQuiver e₀ ha hn
    letI : HasInvolutiveReverse (RemovedVertex v) :=
      removeHasReverse e₀ ha hn
    letI (x y : RemovedVertex v) :
        Fintype (@Quiver.Hom (RemovedVertex v)
          (removeQuiver e₀ ha hn) x y) :=
      removeQuiverHomFintype e₀ ha hn x y
    Fintype.card (@AllArrow (RemovedVertex v) (removeQuiver e₀ ha hn)) ≤
      2 * (n + Fintype.card (RemovedVertex v) - 1) := by sorry
