-- Prove2me | Theorems.hex_f1.hex_04.Thm_GlobalTheory_PositiveIffLtCard_pos_iff_lt_card
-- name    : GlobalTheory.PositiveIffLtCard.pos_iff_lt_card
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:51:58.940906+00:00
-- url     : https://prove2.me/theorems/f10453a7-3b83-4633-838f-94bdb9e24591
-- title:
--   Positive Iff Lt Card: pos iff lt card
-- statement:
--   The Positive Iff Lt Card construction uses the pos iff lt card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PosIffLtCard.lean#L5-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PosIffLtCard.lean#L5-L27

import Mathlib
import Definitions.hex_d4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PosIffLtCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PositiveIffLtCard

theorem GlobalTheory.PositiveIffLtCard.pos_iff_lt_card {N : ℕ} {e : Fin N → ℤ} (he : Antitone e) (i : Fin N) :
    (0 : ℤ) < e i ↔ (i : ℕ) < Finset.card {j : Fin N | (0 : ℤ) < e j} := by sorry
