-- Prove2me | Theorems.hex_fd.hex_0e.Thm_MarshallHall_GeneralGrushko_padSeparated_closure_eq_top
-- name    : MarshallHall.GeneralGrushko.padSeparated_closure_eq_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:54.452351+00:00
-- url     : https://prove2.me/theorems/fd0e63b8-c8f4-5204-a3b9-78ae4ae80f8f
-- title:
--   General Grushko: pad Separated closure eq top
-- statement:
--   The General Grushko construction uses the pad Separated closure eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L231-L247
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L231-L247

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.padSeparated_closure_eq_top {m n : ℕ} (h : m ≤ n)
    (s : Fin m → Sum G H)
    (hs : Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤) :
    Subgroup.closure (Set.range
      (separatedMap ∘ padSeparated h s)) = ⊤ := by sorry
