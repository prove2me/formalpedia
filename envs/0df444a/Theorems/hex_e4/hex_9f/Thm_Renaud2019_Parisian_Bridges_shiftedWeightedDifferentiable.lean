-- Prove2me | Theorems.hex_e4.hex_9f.Thm_Renaud2019_Parisian_Bridges_shiftedWeightedDifferentiable
-- name    : Renaud2019.Parisian.Bridges.shiftedWeightedDifferentiable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:55:55.528392+00:00
-- url     : https://prove2.me/theorems/e49f4eaf-8d17-5581-a014-608912653526
-- title:
--   Integration of exponentially weighted shifted scale derivatives
-- statement:
--   An exponential half-line integral of a shifted derivative equals the weighted scale integral times the rate minus the boundary value. Weighted monotonicity and a unit-window comparison show the terminal term vanishes.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.shiftedWeightedDifferentiable (W : ℝ → ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hN : ∀ x ≥ (0 : ℝ), 0 ≤ W x) (hM : MonotoneOn W (Ici 0))
    (hC : ContinuousOn W (Ici 0)) (hD : ∀ x > 0, DifferentiableAt ℝ W x)
    (hI : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0))
    (hID : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*deriv W y) (Ioi 0)) :
    ∀ x ≥ 0, IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*deriv W (x+y)) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*deriv W (x+y)) =
      θ*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y))-W x := by sorry
