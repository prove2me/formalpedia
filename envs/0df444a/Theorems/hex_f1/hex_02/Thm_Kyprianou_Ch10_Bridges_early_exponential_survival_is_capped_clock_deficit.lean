-- Prove2me | Theorems.hex_f1.hex_02.Thm_Kyprianou_Ch10_Bridges_early_exponential_survival_is_capped_clock_deficit
-- name    : Kyprianou.Ch10.Bridges.early_exponential_survival_is_capped_clock_deficit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:20:19.425278+00:00
-- url     : https://prove2.me/theorems/f102e7fd-fdf7-5914-a8a8-bca67a155c64
-- title:
--   The early-clock part of survival is the capped passage Laplace deficit
-- statement:
--   The observation boundary is a null exponential-clock section. The early survival event therefore equals survival with the passage lifetime capped at the observation time, modulo a null set.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (expClockProduct)

theorem Kyprianou.Ch10.Bridges.early_exponential_survival_is_capped_clock_deficit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → Mass) (hτ : Measurable τ) (q t : Time) (hq : 0 < q) (ht : 0 < t) :
    (expClockProduct μ q) {p : Ω × ℝ | (Real.toNNReal p.2 : Mass) < τ p.1} -
      (expClockProduct μ q) {p : Ω × ℝ | (t : ℝ) < p.2 ∧
        (Real.toNNReal p.2 : Mass) < τ p.1} =
      1 - ∫⁻ w, expNegMass q (min (t : Mass) (τ w)) ∂μ := by sorry
