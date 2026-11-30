-- Prove2me | Theorems.hex_fd.hex_ff.Thm_GlobalTheory_abs_log_norm_det_sign_add_sub_re_trace_le_of_le
-- name    : GlobalTheory.abs_log_norm_det_sign_add_sub_re_trace_le_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:18:00.752011+00:00
-- url     : https://prove2.me/theorems/fdffa805-9b44-41c4-bb63-d4b3ce19b2a9
-- title:
--   Global Theory: abs log norm det sign add sub re trace le of le
-- statement:
--   The Global Theory construction uses the abs log norm det sign add sub re trace le of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L169-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L169-L191

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem GlobalTheory.abs_log_norm_det_sign_add_sub_re_trace_le_of_le {j : n → ℂ}
    (hj : ∀ k, j k = 1 ∨ j k = -1) {E : Matrix n n ℂ} {t : ℝ} (hE : ‖E‖ ≤ t) (ht : t < 1) :
    (diagonal j + E).det ≠ 0 ∧
      |Real.log ‖(diagonal j + E).det‖ - (diagonal j * E).trace.re| ≤
        Fintype.card n * t ^ 2 / (2 * (1 - t)) := by sorry
