-- Prove2me | Theorems.hex_f1.hex_74.Thm_Kyprianou_Ch10_LampertiRepair_one_vertical_line_of_exponential_transform_determines_real_measure
-- name    : Kyprianou.Ch10.LampertiRepair.one_vertical_line_of_exponential_transform_determines_real_measure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:47:41.853487+00:00
-- url     : https://prove2.me/theorems/f174fcbc-1f18-5df6-a2b1-0ce8c7c951e3
-- title:
--   One vertical line of the exponential transform determines the real measure
-- statement:
--   The Fourier transform on that line determines the exponentially tilted measure. The strictly positive finite density can then be removed.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.one_vertical_line_of_exponential_transform_determines_real_measure (μ ν : Measure ℝ) (c : ℝ)
    (hμ : Integrable (fun x : ℝ => Real.exp (c*x)) μ)
    (hν : Integrable (fun x : ℝ => Real.exp (c*x)) ν)
    (heq : ∀ t : ℝ, complexMGF id μ ((c : ℂ) + t * Complex.I) =
      complexMGF id ν ((c : ℂ) + t * Complex.I)) :
    μ = ν := by sorry
