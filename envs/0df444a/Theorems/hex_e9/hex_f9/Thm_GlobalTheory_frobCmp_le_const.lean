-- Prove2me | Theorems.hex_e9.hex_f9.Thm_GlobalTheory_frobCmp_le_const
-- name    : GlobalTheory.frobCmp_le_const
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:50.092816+00:00
-- url     : https://prove2.me/theorems/e9f9cbad-c137-4779-b6b0-ef9341325882
-- title:
--   Global Theory: frob Cmp le const
-- statement:
--   The Global Theory construction uses the frob Cmp le const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusStrictLowerComparisonNearIdentity.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusStrictLowerComparisonNearIdentity.lean#L21-L31

import Mathlib
import Definitions.hex_cf.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusStrictLowerComparisonNearIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Frobenius
open GlobalTheory

theorem GlobalTheory.frobCmp_le_const {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ i j, ‖A i j‖ ≤ ε) : ‖A‖ ≤ r * ε := by sorry
