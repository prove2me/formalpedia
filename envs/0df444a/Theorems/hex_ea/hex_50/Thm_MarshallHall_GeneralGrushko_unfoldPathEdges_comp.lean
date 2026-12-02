-- Prove2me | Theorems.hex_ea.hex_50.Thm_MarshallHall_GeneralGrushko_unfoldPathEdges_comp
-- name    : MarshallHall.GeneralGrushko.unfoldPathEdges_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:23:56.779155+00:00
-- url     : https://prove2.me/theorems/ea506f5c-83f8-5394-85ca-f2e8d6aa419d
-- title:
--   General Grushko: unfold Path Edges comp
-- statement:
--   The General Grushko construction uses the unfold Path Edges comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1188-L1210
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1188-L1210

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

theorem MarshallHall.GeneralGrushko.unfoldPathEdges_comp
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    {x y : UnfoldVertex (allArrowSource e₀)}
    (p : @Quiver.Path (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀) x y) :
    ∀ {z : UnfoldVertex (allArrowSource e₀)}
      (q : @Quiver.Path (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀) y z),
      unfoldPathEdges L e₀
          (@Quiver.Path.comp (UnfoldVertex (allArrowSource e₀))
            (unfoldQuiver L e₀) _ _ _ p q) =
        unfoldPathEdges L e₀ p ++ unfoldPathEdges L e₀ q
    := by sorry
