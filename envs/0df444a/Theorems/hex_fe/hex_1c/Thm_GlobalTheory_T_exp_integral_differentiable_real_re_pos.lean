-- Prove2me | Theorems.hex_fe.hex_1c.Thm_GlobalTheory_T_exp_integral_differentiable_real_re_pos
-- name    : GlobalTheory.T.exp_integral_differentiable_real_re_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:21:10.682579+00:00
-- url     : https://prove2.me/theorems/fe1ce1f1-b181-4765-885a-583f932ee16c
-- title:
--   T: exp integral differentiable real re pos
-- statement:
--   The T construction uses the exp integral differentiable real re pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExpIntegralEntireRealPosStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExpIntegralEntireRealPosStatement.lean#L6-L11

import Mathlib
import Definitions.hex_35.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExpIntegralEntireRealPos
import Mathlib
import Definitions.hex_ed.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExpIntegralEntireRealPosStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exp_integral_differentiable_real_re_pos : ∀ {X : Type} [MeasurableSpace X] (ν : Measure X) (f t : X → ℝ), Measurable f → Measurable t → (∀ y, 0 ≤ f y) →
    Integrable f ν → (∃ R : ℝ, ∀ y, f y ≠ 0 → |t y| ≤ R) →
    Differentiable ℂ (fun s : ℂ => ∫ y, (f y : ℂ) * Complex.exp (s * t y) ∂ν) ∧
    ∀ r : ℝ, (∫ y, (f y : ℂ) * Complex.exp (r * t y) ∂ν).im = 0 ∧
      (0 < ∫ y, f y ∂ν → 0 < (∫ y, (f y : ℂ) * Complex.exp (r * t y) ∂ν).re) := by sorry
