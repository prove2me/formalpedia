-- Prove2me | Theorems.hex_e3.hex_7f.Thm_GlobalTheory_VagueRescale_integral_le_of_small_balls
-- name    : GlobalTheory.VagueRescale.integral_le_of_small_balls
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:17:43.156606+00:00
-- url     : https://prove2.me/theorems/e37fefd2-a145-53a0-8378-801b5c0acd52
-- title:
--   Vague Rescale: integral le of small balls
-- statement:
--   The Vague Rescale construction uses the integral le of small balls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoRescaledIntegralOfDensityOne.lean#L10-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoRescaledIntegralOfDensityOne.lean#L10-L38

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_11.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoRescaledIntegralOfDensityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open GlobalTheory GlobalTheory.VagueRescale

theorem GlobalTheory.VagueRescale.integral_le_of_small_balls {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] (κ : ℝ) (hκ : 0 ≤ κ)
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (h : ∀ x ∈ U, ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal κ * ν (Metric.closedBall x r))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (h0 : ∀ x, 0 ≤ f x) (hU : ∀ x ∉ U, f x = 0) :
    ∫ x, f x ∂μ ≤ κ * ∫ x, f x ∂ν := by sorry
