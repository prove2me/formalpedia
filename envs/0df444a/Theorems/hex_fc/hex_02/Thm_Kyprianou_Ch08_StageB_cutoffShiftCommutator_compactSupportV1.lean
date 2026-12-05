-- Prove2me | Theorems.hex_fc.hex_02.Thm_Kyprianou_Ch08_StageB_cutoffShiftCommutator_compactSupportV1
-- name    : Kyprianou.Ch08.StageB.cutoffShiftCommutator_compactSupportV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:34:14.291226+00:00
-- url     : https://prove2.me/theorems/fc028dd5-0444-54ec-915e-4171a47b344b
-- title:
--   Compact support of a truncated localized convolution commutator
-- statement:
--   When the kernel and cutoffs have the prescribed compact supports, the localized convolution commutator is compactly supported.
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

theorem Kyprianou.Ch08.StageB.cutoffShiftCommutator_compactSupportV1 (x₀ : ℝ) (hx₀ : 0 < x₀) (D : PositiveRegularityCutoffsV1 x₀)
    (H U : ℝ → ℝ) (hHz : ∀ t ≤ 0, H t = 0) :
    HasCompactSupport (shiftCommutatorV1 (D.β * H) D.χ U) := by sorry
