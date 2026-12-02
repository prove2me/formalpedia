-- Prove2me | Theorems.hex_da.hex_38.Thm_Exchangeability_Probability_condExp_L1_lipschitz
-- name    : Exchangeability.Probability.condExp_L1_lipschitz
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-02T15:45:13.547146+00:00
-- url     : https://prove2.me/theorems/da38811d-7104-5bf9-a79c-7421a8b8c6ef
-- title:
--   Exchangeability.Probability.condExp L1 lipschitz
-- statement:
--   Theorem `Exchangeability.Probability.condExp_L1_lipschitz` from the Lean 4 formalization of exchangeability and de Finetti's theorem; statement taken unchanged from the source library.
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

theorem Exchangeability.Probability.condExp_L1_lipschitz [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ ω, |μ[f|m] ω - μ[g|m] ω| ∂μ ≤ ∫ ω, |f ω - g ω| ∂μ := by sorry
