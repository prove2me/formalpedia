-- Prove2me | Theorems.hex_ec.hex_f5.Thm_MarshallHall_GeneralGrushko_unfold_duplicate_safe_tail
-- name    : MarshallHall.GeneralGrushko.unfold_duplicate_safe_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:25:08.9199+00:00
-- url     : https://prove2.me/theorems/ecf5f31d-60ba-5e4e-b5bc-e8ac28dce680
-- title:
--   General Grushko: unfold duplicate safe tail
-- statement:
--   The General Grushko construction uses the unfold duplicate safe tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1484-L1516
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1484-L1516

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

theorem MarshallHall.GeneralGrushko.unfold_duplicate_safe_tail
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    {b : Symmetrify V}
    (q : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _)
      (show V from allArrowTarget e₀)
      b)
    (hq : L.symmIsMonochromatic q (unfoldEdgeColor L e₀))
    (hread : L.symmPathRead q =
      (separatedMap (allArrowLabel L e₀))⁻¹) :
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
    letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
      unfoldHasReverse L e₀
    foldSymmPathAvoid (qV := unfoldQuiver L e₀)
        (allArrowOf (unfoldDuplicateForward L e₀))
        ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver L e₀)).mapPath
          (unfoldSymmMonochromaticPath L e₀
            (unfoldEdgeColor L e₀) q hq)) ∧
      (unfoldLabelling L e₀).symmPathRead
        (unfoldDuplicateFoldPath L e₀ q hq) = 1 := by sorry
