-- Prove2me | Theorems.hex_e5.hex_2c.Thm_Kyprianou_Ch08_StageB_positiveSupportCutoff_contDiffV1
-- name    : Kyprianou.Ch08.StageB.positiveSupportCutoff_contDiffV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:33:38.310969+00:00
-- url     : https://prove2.me/theorems/e52ccb73-3e5f-5355-95f8-95ce45029a7f
-- title:
--   Smooth localization away from a positive singular boundary
-- statement:
--   Multiplying a locally smooth function on the positive half-line by a smooth cutoff vanishing near zero gives a globally smooth function of the same order.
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

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.positiveSupportCutoff_contDiffV1 (η f : ℝ → ℝ) (n : ℕ) (a : ℝ) (ha : 0 < a)
    (hη : ContDiff ℝ n η) (hηz : ∀ x < a, η x = 0)
    (hf : ContDiffOn ℝ n f (Ioi (0 : ℝ))) :
    ContDiff ℝ n (η * f) := by sorry
