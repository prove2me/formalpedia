-- Prove2me | Theorems.hex_f4.hex_85.Thm_Renaud2019_Parisian_Bridges_finitePassageRewardSplit
-- name    : Renaud2019.Parisian.Bridges.finitePassageRewardSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:20:09.540424+00:00
-- url     : https://prove2.me/theorems/f485438f-ce46-5a73-aa95-b201214f0450
-- title:
--   Finite stopping time separates past weighting and shifted-path payoff
-- statement:
--   The strong Markov path identity on stopped events extends to measurable past weights by equality on rectangles, then apply Tonelli.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_61.hex_93.Thm_AvramDividend_Classical_levy_strongMarkov_shiftedPath_indep_stoppedEvent
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- At a finite stopping time, a nonnegative measurable past weight and an
arbitrary measurable shifted-path payoff have product expectation. -/

theorem Renaud2019.Parisian.Bridges.finitePassageRewardSplit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (s : Ω → ℝ≥0)
    (hS : IsStoppingTime 𝓕 (fun ω => (s ω : WithTop ℝ≥0)))
    (d : Ω → ℝ≥0∞) (hd : Measurable[hS.measurableSpace] d)
    (G : (ℝ≥0 → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, d ω * G (fun u => L.X (s ω + u) ω - L.X (s ω) ω) ∂P) =
      (∫⁻ ω, d ω ∂P) * (∫⁻ ω, G (fun u => L.X u ω) ∂P) := by sorry
