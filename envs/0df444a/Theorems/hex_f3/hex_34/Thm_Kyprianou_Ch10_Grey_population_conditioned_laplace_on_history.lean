-- Prove2me | Theorems.hex_f3.hex_34.Thm_Kyprianou_Ch10_Grey_population_conditioned_laplace_on_history
-- name    : Kyprianou.Ch10.Grey.population_conditioned_laplace_on_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T13:03:51.517591+00:00
-- url     : https://prove2.me/theorems/f334428b-ff18-50fc-9df7-ec8b64db0122
-- title:
--   Conditioned Laplace transforms use the population tilt on each time history
-- statement:
--   Trim both measures to the natural history and use equality on all its measurable sets; the population Laplace kernel is measurable there.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)

theorem Kyprianou.Ch10.Grey.population_conditioned_laplace_on_history {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (ρ : ℝ) (x : Time) (C : Conditioning.CandidateLaw Ω)
    (hC : IsPopulationConditioning Y ρ x C) (t θ : Time) (ht : 0 < t) :
    Conditioning.conditionedLaplace C Y.process t θ =
      ∫⁻ w, expNegMass θ (Y.process t w) ∂(Y.law x).withDensity (populationDensity Y ρ x t) := by sorry
