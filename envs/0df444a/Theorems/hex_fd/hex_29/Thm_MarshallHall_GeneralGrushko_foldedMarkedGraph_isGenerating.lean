-- Prove2me | Theorems.hex_fd.hex_29.Thm_MarshallHall_GeneralGrushko_foldedMarkedGraph_isGenerating
-- name    : MarshallHall.GeneralGrushko.foldedMarkedGraph_isGenerating
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:19:53.201869+00:00
-- url     : https://prove2.me/theorems/fd29e17f-62dc-5394-bf1d-aba209ca877f
-- title:
--   General Grushko: folded Marked Graph is Generating
-- statement:
--   The General Grushko construction uses the folded Marked Graph is Generating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1522-L1538
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1522-L1538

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

theorem MarshallHall.GeneralGrushko.foldedMarkedGraph_isGenerating {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path V _ (allArrowTarget e₀) b)
    (hq : foldPathAvoid e₀ q)
    (hread : M.labeling.pathRead q =
      (separatedMap (allArrowLabel M.labeling e₀))⁻¹)
    (hM : M.IsGenerating) :
    (@MarkedBinaryGraph.IsGenerating n G H (foldVertex a b) _ _
      (foldQuiver e₀) (foldHasReverse e₀)
      (foldedMarkedGraph M e₀ ha q hq)) := by sorry
