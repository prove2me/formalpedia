-- Prove2me | Theorems.hex_fb.hex_f5.Thm_MarshallHall_GeneralGrushko_roseWords_length_le
-- name    : MarshallHall.GeneralGrushko.roseWords_length_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:20:20.773881+00:00
-- url     : https://prove2.me/theorems/fbf5e02a-8c29-5982-82c2-1d596d704d55
-- title:
--   General Grushko: rose Words length le
-- statement:
--   The General Grushko construction uses the rose Words length le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoInvariant.lean#L95-L103
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoInvariant.lean#L95-L103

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

theorem MarshallHall.GeneralGrushko.roseWords_length_le {n : ℕ} (w : Fin n → List (Sum G H)) :
    (∑ i : Fin n, (w i).length) ≤
      n + ∑ i : Fin n, ((w i).length - 1) := by sorry
