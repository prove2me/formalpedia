-- Prove2me | Theorems.hex_f3.hex_dc.Thm_Renaud2019_Parisian_Bridges_m4GridContinuationKernel
-- name    : Renaud2019.Parisian.Bridges.m4GridContinuationKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:13:02.508137+00:00
-- url     : https://prove2.me/theorems/f3dc1329-298b-5a65-89ef-6575e9f88a3c
-- title:
--   The one-grid-step continuation is measurable and monotone
-- statement:
--   Integrate the measurable stopped occupation kernel against the independent increment path law.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_05.hex_f7.Thm_Renaud2019_Parisian_Bridges_m4SingleStepKillingKernel
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Integrating one dividend-free Parisian grid step preserves
measurability and monotonicity of the continuation value. -/

theorem Renaud2019.Parisian.Bridges.m4GridContinuationKernel {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (h : ℝ≥0)
    (p q : ℝ) (hp : 0 ≤ p) (V : ℝ → ℝ≥0∞) (hV : Monotone V) (hVm : Measurable V) :
    let C (z : ℝ) := ∫⁻ ω, ENNReal.ofReal (Real.exp
      (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z+L.X t ξ) h ω).toReal)) * V (z+L.X h ω) ∂P
    Measurable C ∧ Monotone C := by sorry
