-- Prove2me | Theorems.hex_e7.hex_85.Thm_MarshallHall_GeneralGrushko_exists_safe_folded_marked_graph_of_geometrically_simple
-- name    : MarshallHall.GeneralGrushko.exists_safe_folded_marked_graph_of_geometrically_simple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:20:47.916586+00:00
-- url     : https://prove2.me/theorems/e7852189-9c00-5d91-968a-922353cc5ff0
-- title:
--   General Grushko: exists safe folded marked graph of geometrically simple
-- statement:
--   The General Grushko construction uses the exists safe folded marked graph of geometrically simple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1824-L1856
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1824-L1856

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

theorem MarshallHall.GeneralGrushko.exists_safe_folded_marked_graph_of_geometrically_simple {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {a b : V} (hab : a ≠ b)
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a b)
    (hp : M.labeling.symmPathRead p = 1)
    (hsimple : GeometricallySimple (qV := qV) p)
    (hgen : M.IsGenerating) (hconn : M.WeaklyConnected) :
    ∃ e₀ : AllArrow (V := V),
      ∃ ha : allArrowSource e₀ = a,
        ∃ q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
          ((@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀))
          ((@Quiver.Symmetrify.of V qV).obj b),
          ∃ hq : foldSymmPathAvoid e₀ q,
            @MarkedBinaryGraph.IsGenerating n G H (foldVertex a b) _ _
                (foldQuiver e₀) (foldHasReverse e₀)
                (foldedMarkedGraphSymm M e₀ ha q hq) ∧
            @MarkedBinaryGraph.WeaklyConnected n G H (foldVertex a b) _ _
                (foldQuiver e₀) (foldHasReverse e₀)
                (foldedMarkedGraphSymm M e₀ ha q hq) ∧
            Fintype.card (foldVertex a b) < Fintype.card V := by sorry
