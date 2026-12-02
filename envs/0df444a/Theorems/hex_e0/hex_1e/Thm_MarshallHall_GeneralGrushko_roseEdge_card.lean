-- Prove2me | Theorems.hex_e0.hex_1e.Thm_MarshallHall_GeneralGrushko_roseEdge_card
-- name    : MarshallHall.GeneralGrushko.roseEdge_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:20:20.617719+00:00
-- url     : https://prove2.me/theorems/e01ee8c4-d136-5503-a108-dca032a149ff
-- title:
--   General Grushko: rose Edge card
-- statement:
--   The General Grushko construction uses the rose Edge card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoInvariant.lean#L79-L86
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoInvariant.lean#L79-L86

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

theorem MarshallHall.GeneralGrushko.roseEdge_card {n : ℕ} (w : Fin n → List (Sum G H)) :
    Fintype.card (RoseEdge w) =
      2 * ∑ i : Fin n, (w i).length := by sorry
