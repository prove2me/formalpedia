-- Prove2me | Theorems.hex_ec.hex_e3.Thm_LoeffenRenaud2010_Bridges_finite_mean_of_right_exponential_slope
-- name    : LoeffenRenaud2010.Bridges.finite_mean_of_right_exponential_slope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:44:29.704292+00:00
-- url     : https://prove2.me/theorems/ece3c501-6181-5970-9ea3-a8ca7e5005b3
-- title:
--   A finite right exponential-moment slope gives an integrable increment
-- statement:
--   Use Fatou on the nonnegative deficit between the unit exponential secant and small-parameter secants.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.finite_mean_of_right_exponential_slope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y)
    (hExp : ∀ t : ℝ, 0 < t → t ≤ 1 → Integrable (fun x => Real.exp (t*Y x)) μ)
    (m : ℝ)
    (hm : Tendsto (fun t => ((∫ x, Real.exp (t*Y x) ∂μ)-μ.real univ)/t)
      (𝓝[>] (0 : ℝ)) (𝓝 m)) :
    Integrable Y μ := by
  sorry
