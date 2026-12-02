-- Prove2me | Theorems.hex_f9.hex_4f.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_loopNielsenEquivalent_read
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.loopNielsenEquivalent_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:31.351623+00:00
-- url     : https://prove2.me/theorems/f94fdd9a-1e5e-4776-bf65-d86e43e7e7c3
-- title:
--   Binary Labelling: loop Nielsen Equivalent read
-- statement:
--   The Binary Labelling construction uses the loop Nielsen Equivalent read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L717-L723
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L717-L723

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
open MarshallHall.GeneralGrushko.BinaryLabelling
variable (L : BinaryLabelling (G := G) (H := H) (V := V))

theorem MarshallHall.GeneralGrushko.BinaryLabelling.loopNielsenEquivalent_read {b : V} {n : ℕ}
    {x y : Fin n → Path b b} (h : LoopNielsenEquivalent x y) :
    NielsenEquivalent (L.loopRead x) (L.loopRead y) := by sorry
