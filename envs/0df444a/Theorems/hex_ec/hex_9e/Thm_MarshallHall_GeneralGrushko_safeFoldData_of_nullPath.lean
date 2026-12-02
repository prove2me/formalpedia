-- Prove2me | Theorems.hex_ec.hex_9e.Thm_MarshallHall_GeneralGrushko_safeFoldData_of_nullPath
-- name    : MarshallHall.GeneralGrushko.safeFoldData_of_nullPath
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:20:41.796802+00:00
-- url     : https://prove2.me/theorems/ec9e5dc1-9f7d-519d-b102-b1cc5bbc5c11
-- title:
--   General Grushko: safe Fold Data of null Path
-- statement:
--   The General Grushko construction uses the safe Fold Data of null Path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1717-L1737
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1717-L1737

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

theorem MarshallHall.GeneralGrushko.safeFoldData_of_nullPath {a b : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (p : @Quiver.Path V _ a b) (hp : L.pathRead p = 1)
    (hdecomp : ∃ (c : V) (e : a ⟶ c) (q : @Quiver.Path V _ c b),
      p = e.toPath.comp q ∧ foldPathAvoid (allArrowOf e) q) :
    ∃ (c : V) (e : a ⟶ c) (q : @Quiver.Path V _ c b),
      p = e.toPath.comp q ∧ foldPathAvoid (allArrowOf e) q ∧
        L.pathRead q =
          (separatedMap (allArrowLabel L (allArrowOf e)))⁻¹ := by sorry
