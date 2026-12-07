-- Prove2me | Theorems.hex_f3.hex_26.Thm_Kyprianou_Ch10_Bridges_exponential_clock_survival_equals_one_minus_passage_laplace
-- name    : Kyprianou.Ch10.Bridges.exponential_clock_survival_equals_one_minus_passage_laplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:54:35.497552+00:00
-- url     : https://prove2.me/theorems/f326877f-4980-5817-ac0e-ee8753c15987
-- title:
--   Independent exponential survival is one minus the passage-time Laplace transform
-- statement:
--   Use product integration and evaluate the continuous exponential CDF on each finite positive passage-time section. Zero and infinite lifetimes are handled separately.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (expClockProduct)

theorem Kyprianou.Ch10.Bridges.exponential_clock_survival_equals_one_minus_passage_laplace {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (τ : Ω → Mass) (hτ : Measurable τ)
    (q : Time) (hq : 0 < q) :
    (expClockProduct μ q) {p : Ω × ℝ | (Real.toNNReal p.2 : Mass) < τ p.1} =
      1 - ∫⁻ w, expNegMass q (τ w) ∂μ := by sorry
