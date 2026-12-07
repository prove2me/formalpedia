-- Prove2me | Theorems.hex_e2.hex_90.Thm_Kyprianou_Ch10_LampertiRepair_negative_laplace_determines_real_measure
-- name    : Kyprianou.Ch10.LampertiRepair.negative_laplace_determines_real_measure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:22:18.918709+00:00
-- url     : https://prove2.me/theorems/e29048ee-f8dc-5f6c-851c-e891c8492fde
-- title:
--   Negative Laplace moments determine a measure on the entire real line
-- statement:
--   Extend agreement on the negative real axis to its complex half-plane, then recover the measure by an integrable exponential tilt and Fourier uniqueness.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.negative_laplace_determines_real_measure (μ ν : Measure ℝ)
    (hμ : ∀ q > (0:ℝ), Integrable (fun x : ℝ => Real.exp (-q*x)) μ)
    (hν : ∀ q > (0:ℝ), Integrable (fun x : ℝ => Real.exp (-q*x)) ν)
    (heq : ∀ q > (0:ℝ), (∫ x, Real.exp (-q*x) ∂μ) = ∫ x, Real.exp (-q*x) ∂ν) :
    μ = ν := by sorry
