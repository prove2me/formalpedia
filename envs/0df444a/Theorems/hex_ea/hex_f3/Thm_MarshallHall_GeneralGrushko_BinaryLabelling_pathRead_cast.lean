-- Prove2me | Theorems.hex_ea.hex_f3.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_pathRead_cast
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.pathRead_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:15:21.172146+00:00
-- url     : https://prove2.me/theorems/eaf33997-4368-5f20-8e53-cc674c7a6667
-- title:
--   Binary Labelling: path Read cast
-- statement:
--   The Binary Labelling construction uses the path Read cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L77-L80
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L77-L80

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.pathRead_cast {a b a' b' : V} (ha : a = a') (hb : b = b')
    (p : Path a b) :
    L.pathRead (p.cast ha hb) = L.pathRead p := by sorry
