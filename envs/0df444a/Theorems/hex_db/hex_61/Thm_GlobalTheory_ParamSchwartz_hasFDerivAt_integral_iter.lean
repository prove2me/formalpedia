-- Prove2me | Theorems.hex_db.hex_61.Thm_GlobalTheory_ParamSchwartz_hasFDerivAt_integral_iter
-- name    : GlobalTheory.ParamSchwartz.hasFDerivAt_integral_iter
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:58:28.563473+00:00
-- url     : https://prove2.me/theorems/db61bc4b-59bb-4a8f-91f1-7dd520b0154c
-- title:
--   Param Schwartz: has FDeriv At integral iter
-- statement:
--   The Param Schwartz construction uses the has FDeriv At integral iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzValuedIntegralLinear.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzValuedIntegralLinear.lean#L11-L31

import Mathlib
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ParamSchwartz
variable {Ω E F' : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']

theorem GlobalTheory.ParamSchwartz.hasFDerivAt_integral_iter (g : Ω → E → F') (hg : ∀ t, ContDiff ℝ ∞ (g t))
    (hmeas : ∀ (n : ℕ) y, AEStronglyMeasurable (fun t => iteratedFDeriv ℝ n (g t) y) μ)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Integrable (b n) μ)
    (hbd : ∀ n t y, ‖iteratedFDeriv ℝ n (g t) y‖ ≤ b n t) (k : ℕ) (y₀ : E) :
    HasFDerivAt (fun y => ∫ t, iteratedFDeriv ℝ k (g t) y ∂μ)
      (∫ t, continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F'
        (iteratedFDeriv ℝ (k + 1) (g t) y₀) ∂μ) y₀ := by sorry
