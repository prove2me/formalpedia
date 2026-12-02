-- Prove2me | Theorems.hex_ec.hex_4c.Thm_MarshallHall_GeneralGrushko_MarkedBinaryGraph_read_nielsenEquivalent
-- name    : MarshallHall.GeneralGrushko.MarkedBinaryGraph.read_nielsenEquivalent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:16:40.382737+00:00
-- url     : https://prove2.me/theorems/ec4cb52f-9eed-526a-a534-6d9619cf1b7c
-- title:
--   Marked Binary Graph: read nielsen Equivalent
-- statement:
--   The Marked Binary Graph construction uses the read nielsen Equivalent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L765-L768
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L765-L768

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

theorem MarshallHall.GeneralGrushko.MarkedBinaryGraph.read_nielsenEquivalent {x y : Fin n → Path M.base M.base}
    (h : BinaryLabelling.LoopNielsenEquivalent x y) :
    NielsenEquivalent (M.labeling.loopRead x) (M.labeling.loopRead y) := by sorry
