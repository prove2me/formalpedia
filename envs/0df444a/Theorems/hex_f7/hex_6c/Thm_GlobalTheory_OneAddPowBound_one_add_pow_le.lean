-- Prove2me | Theorems.hex_f7.hex_6c.Thm_GlobalTheory_OneAddPowBound_one_add_pow_le
-- name    : GlobalTheory.OneAddPowBound.one_add_pow_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:05:43.863026+00:00
-- url     : https://prove2.me/theorems/f76cb106-7b7b-4f94-bc69-c53e91d774ad
-- title:
--   One Add Pow Bound: one add pow le
-- statement:
--   The One Add Pow Bound construction uses the one add pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneAddPowLe.lean#L5-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneAddPowLe.lean#L5-L20

import Mathlib
import Definitions.hex_18.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.OneAddPowBound

theorem GlobalTheory.OneAddPowBound.one_add_pow_le : ∀ {t : ℝ}, (0 : ℝ) ≤ t → ∀ (k : ℕ),
    ((1 : ℝ) + t) ^ k ≤ (2 : ℝ) ^ k * ((1 : ℝ) + t ^ k) := by sorry
