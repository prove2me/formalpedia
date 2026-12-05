-- Prove2me | Theorems.hex_dd.hex_a8.Thm_Kyprianou_Ch08_StageB_geometricRenewalDensity_contDiffOn_iffV1
-- name    : Kyprianou.Ch08.StageB.geometricRenewalDensity_contDiffOn_iffV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:43:55.423943+00:00
-- url     : https://prove2.me/theorems/dda83bc3-9812-5562-a0b4-05a1a28683f5
-- title:
--   Equivalent finite smoothness of a causal renewal kernel and its renewal density
-- statement:
--   If the original kernel and the renewal density both have norm mass below one and their argument-weighted kernels have bounded variation, the pointwise renewal identity transfers every finite order of smoothness in both directions on the strictly positive half-line.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Theorems.hex_1e.hex_5b.Thm_Kyprianou_Ch08_StageB_causalConvolutionEquation_localGainV1

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.geometricRenewalDensity_contDiffOn_iffV1 (K R : ℝ → ℝ) (n : ℕ)
    (hKm : Measurable K) (hRm : Measurable R)
    (hKI : Integrable K volume) (hRI : Integrable R volume)
    (hKz : ∀ t ≤ 0, K t = 0) (hRz : ∀ t ≤ 0, R t = 0)
    (hKmLt : (∫ t : ℝ, ‖K t‖) < 1) (hRmLt : (∫ t : ℝ, ‖R t‖) < 1)
    (hKc : ContinuousOn K (Ioi (0 : ℝ))) (hRc : ContinuousOn R (Ioi (0 : ℝ)))
    (hKBV : BoundedVariationOn (fun t : ℝ => t * K t) univ)
    (hRBV : BoundedVariationOn (fun t : ℝ => t * R t) univ)
    (hEq : R = K + boundedTranslateIntegralV1 K R) :
    ContDiffOn ℝ n R (Ioi (0 : ℝ)) ↔ ContDiffOn ℝ n K (Ioi (0 : ℝ)) := by sorry
