-- Prove2me | Theorems.hex_fb.hex_02.Thm_ExPostPrivacy_pinned_covariance
-- name    : ExPostPrivacy.pinned_covariance
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:40:53.740048+00:00
-- url     : https://prove2.me/theorems/fb024e3d-81c5-5df5-8f38-de3798abf274
-- title:
--   Covariance of a bridge with square-integrable random start
-- statement:
--   For a vector Brownian motion pinned to a fixed endpoint at positive time T and an independent square-integrable start, the covariance between coordinates i and j at times s,t in the segment is the start covariance weighted by (1−s/T)(1−t/T), plus min(s,t)−st/T when the coordinates coincide.
-- source:
--   Supporting result for Whitehouse et al. https://arxiv.org/pdf/2206.07234 Lemma B.2.

import Definitions.hex_34.hex_82.Def_ExPostPrivacy_Bridges

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem pinned_covariance {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ≥0 → Ω → Vec d) (hB : VectorBM B μ)
    (A : Ω → Vec d) (hA : Measurable A) (h2 : MemLp A 2 μ) (b : Vec d)
    (hind : IndepFun A (fun w t => B t w) μ) (T : ℝ≥0) (hT : 0 < T)
    (s t : ℝ≥0) (hs : s ≤ T) (ht : t ≤ T) (i j : Fin d) :
    bridgeCov μ (pinned T A b B) s t i j =
      (1-(s : ℝ)/T)*(1-(t : ℝ)/T) * covariance (fun w => A w i) (fun w => A w j) μ +
      (if i = j then min (s : ℝ) (t : ℝ) - (s : ℝ)*t/T else 0) := by sorry

end ExPostPrivacy
