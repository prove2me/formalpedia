-- Prove2me | Theorems.hex_f1.hex_36.Thm_HKOT23_FiniteSampler_uniform_finite_measure_integral
-- name    : HKOT23.FiniteSampler.uniform_finite_measure_integral
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:42:19.42792+00:00
-- url     : https://prove2.me/theorems/f136b573-4239-5795-9581-2c1a835fb80e
-- title:
--   Exact integral of a uniform finite pushforward
-- statement:
--   The equally weighted sum of point masses is a probability measure and its integral is the arithmetic mean.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

set_option autoImplicit false
set_option linter.all false

open MeasureTheory
open scoped ENNReal

theorem HKOT23.FiniteSampler.uniform_finite_measure_integral {J X E : Type*} [Fintype J] [Nonempty J] [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : J → X)
    (F : X → E) :
    let μ := (Fintype.card J:ℝ≥0∞)⁻¹ • ∑ j : J, Measure.dirac (v j)
    IsProbabilityMeasure μ ∧ ∫ x, F x ∂μ = (Fintype.card J:ℝ)⁻¹ • ∑ j, F (v j) := by sorry
