-- Prove2me | Theorems.hex_e8.hex_30.Thm_GlobalTheory_bar_gap_param_ineq
-- name    : GlobalTheory.bar_gap_param_ineq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:13:43.795362+00:00
-- url     : https://prove2.me/theorems/e830c054-75e1-447f-afcd-208a07cb2223
-- title:
--   Global Theory: bar gap param ineq
-- statement:
--   The Global Theory construction uses the bar gap param ineq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BarGapParameterInequality.lean#L5-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BarGapParameterInequality.lean#L5-L41

import Mathlib
import Definitions.hex_c9.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarGapParameterInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.bar_gap_param_ineq : ∀ (T D c0 h0 N f m k PP : ℝ), 4 * D + 4 ≤ T → 4 * T ^ 2 ≤ h0 → PP * T * N * f ^ 2 * m ^ 2 * k * D ≤ h0 →
    4 * (c0 + 2 * N + T + D + 1) ≤ h0 → 0 ≤ c0 → c0 ≤ 22 * f ^ 2 * N ^ 4 → D = f * (N * (N - 1) / 2) → 40 ≤ PP →
    N + 4 ≤ 2 * k → 2 ≤ m → 6 ≤ N → 8 ≤ f →
    (T + c0) * (T + D + 1) + c0 + 2 * N - 2 ≤ h0 ∧ 2 * N + D ≤ T := by sorry
