-- Prove2me | Theorems.hex_e4.hex_53.Thm_MarshallHall_GeneralGrushko_word_pair_tail_length_le
-- name    : MarshallHall.GeneralGrushko.word_pair_tail_length_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:07:23.372651+00:00
-- url     : https://prove2.me/theorems/e453f2c6-6d4d-533d-b39d-fec816152731
-- title:
--   General Grushko: word pair tail length le
-- statement:
--   The General Grushko construction uses the word pair tail length le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L201-L221
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L201-L221

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.word_pair_tail_length_le {b : Bool}
    (w : Monoid.CoprodI.Word (binaryFamily G H)) :
    (Monoid.CoprodI.Word.equivPair b w).tail.toList.length ≤ w.toList.length := by sorry
