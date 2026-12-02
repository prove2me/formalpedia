-- Prove2me | Theorems.hex_7c.hex_33.Thm_Exchangeability_Probability_integrable_indicator_comp
-- name    : Exchangeability.Probability.integrable_indicator_comp
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-02T15:46:01.383324+00:00
-- url     : https://prove2.me/theorems/7c332272-ed12-56c1-90b0-5d81e9fef36f
-- title:
--   Exchangeability.Probability.integrable indicator comp
-- statement:
--   Theorem `Exchangeability.Probability.integrable_indicator_comp` from the Lean 4 formalization of exchangeability and de Finetti's theorem; statement taken unchanged from the source library.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

set_option autoImplicit true


open scoped MeasureTheory ProbabilityTheory Topology
open MeasureTheory Filter Set Function
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem Exchangeability.Probability.integrable_indicator_comp
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → α} (hX : Measurable X)
    {B : Set α} (hB : MeasurableSet B) :
    Integrable ((Set.indicator B (fun _ => (1 : ℝ))) ∘ X) μ := by sorry
