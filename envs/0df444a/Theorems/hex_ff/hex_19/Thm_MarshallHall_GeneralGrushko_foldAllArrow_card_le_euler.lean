-- Prove2me | Theorems.hex_ff.hex_19.Thm_MarshallHall_GeneralGrushko_foldAllArrow_card_le_euler
-- name    : MarshallHall.GeneralGrushko.foldAllArrow_card_le_euler
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:21:51.796043+00:00
-- url     : https://prove2.me/theorems/ff190ee0-5780-54f2-8f5a-8f5cd2070d3b
-- title:
--   General Grushko: fold All Arrow card le euler
-- statement:
--   The General Grushko construction uses the fold All Arrow card le euler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoInvariant.lean#L118-L129
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoInvariant.lean#L118-L129

import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.foldAllArrow_card_le_euler {V : Type u} [Fintype V]
    [qV : Quiver V] [hV : HasInvolutiveReverse V]
    [∀ a b : V, Fintype (a ⟶ b)] {n : ℕ}
    {a b : V} (e₀ : AllArrow (V := V)) (hab : a ≠ b)
    (hfree : ∀ e : AllArrow (V := V), allArrowReverse e ≠ e)
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1)) :
    Fintype.card (@AllArrow (foldVertex a b) (foldQuiver e₀)) ≤
      2 * (n + Fintype.card (foldVertex a b) - 1) := by sorry
