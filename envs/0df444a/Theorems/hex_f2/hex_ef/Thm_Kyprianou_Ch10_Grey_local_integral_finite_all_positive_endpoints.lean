-- Prove2me | Theorems.hex_f2.hex_ef.Thm_Kyprianou_Ch10_Grey_local_integral_finite_all_positive_endpoints
-- name    : Kyprianou.Ch10.Grey.local_integral_finite_all_positive_endpoints
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T13:44:51.32717+00:00
-- url     : https://prove2.me/theorems/f2efe549-1c6d-5d60-9e24-f7ad4bb219f9
-- title:
--   Local integrability near zero gives finiteness at every positive cutoff
-- statement:
--   Shorter intervals only decrease the integral; longer intervals add a continuous integrable contribution away from zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology Interval

theorem Kyprianou.Ch10.Grey.local_integral_finite_all_positive_endpoints (f : ℝ → ℝ) (hC : ContinuousOn f (Ioi (0 : ℝ)))
    (hN : ∀ v : ℝ, 0 < v → 0 ≤ f v) (q : ℝ) (hq : 0 < q) :
    ((∫⁻ s in Ioc (0 : ℝ) q, ENNReal.ofReal (f s) ∂volume) < ⊤) ↔
      ∃ a : ℝ, 0 < a ∧ (∫⁻ s in Ioc (0 : ℝ) a, ENNReal.ofReal (f s) ∂volume) < ⊤ := by sorry
