-- Prove2me | Theorems.hex_e4.hex_63.Thm_MarshallHall_GeneralGrushko_MarkedBinaryGraph_generating_of_loopNielsenEquivalent
-- name    : MarshallHall.GeneralGrushko.MarkedBinaryGraph.generating_of_loopNielsenEquivalent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:16:40.681912+00:00
-- url     : https://prove2.me/theorems/e463c625-e17f-5239-9d5d-c14af3de2848
-- title:
--   Marked Binary Graph: generating of loop Nielsen Equivalent
-- statement:
--   The Marked Binary Graph construction uses the generating of loop Nielsen Equivalent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L770-L776
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L770-L776

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.MarkedBinaryGraph
variable (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)

theorem MarshallHall.GeneralGrushko.MarkedBinaryGraph.generating_of_loopNielsenEquivalent
    {x y : Fin n → Path M.base M.base}
    (hx : Subgroup.closure (Set.range (M.labeling.loopRead x)) = ⊤)
    (h : BinaryLabelling.LoopNielsenEquivalent x y) :
    Subgroup.closure (Set.range (M.labeling.loopRead y)) = ⊤ := by sorry
