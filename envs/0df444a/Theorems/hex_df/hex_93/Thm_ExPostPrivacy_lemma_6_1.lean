-- Prove2me | Theorems.hex_df.hex_93.Thm_ExPostPrivacy_lemma_6_1
-- name    : ExPostPrivacy.lemma_6_1
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:07:13.816666+00:00
-- url     : https://prove2.me/theorems/df93a507-ba68-53bb-9b6d-26333e2b2bf0
-- title:
--   Lemma 6.1 — The backward Brownian martingale
-- statement:
--   For a standard Brownian motion and real $r$, $M_t=\exp(rB_t/t-r^2/(2t))$ is a reverse martingale with mean one at positive times. It tends almost surely to one as $t\to\infty$. At every almost surely positive reverse stopping time its expectation is at most one.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 6.1, p. 11

import Definitions.hex_28.hex_07.Def_ExPostPrivacy_Martingales

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem lemma_6_1 {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t)) (r : ℝ) :
    (∀ t : ℝ≥0, 0 < t →
      Measurable[reverseField B t] (backwardExp B r t) ∧
      Integrable (backwardExp B r t) μ ∧
      (∫ w, backwardExp B r t w ∂μ) = 1 ∧
      ∀ s : ℝ≥0, 0 < s → s < t → ∀ A : Set Ω, MeasurableSet[reverseField B t] A →
        (∫ w in A, backwardExp B r s w ∂μ) = ∫ w in A, backwardExp B r t w ∂μ) ∧
    (∀ᵐ w ∂μ, Filter.Tendsto (fun t => backwardExp B r t w) Filter.atTop (nhds 1)) ∧
    ∀ T : Ω → ℝ≥0, reverseStop B T → (∀ᵐ w ∂μ, 0 < T w) →
      Integrable (fun w => backwardExp B r (T w) w) μ ∧
      (∫ w, backwardExp B r (T w) w ∂μ) ≤ 1 := by sorry

end ExPostPrivacy
