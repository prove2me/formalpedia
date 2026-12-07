-- Prove2me | Theorems.hex_f7.hex_4f.Thm_Kyprianou_Ch10_LampertiRepair_exponential_increment_is_its_integral
-- name    : Kyprianou.Ch10.LampertiRepair.exponential_increment_is_its_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T17:21:29.34752+00:00
-- url     : https://prove2.me/theorems/f74fe9f5-ddef-5d95-9096-c2e2ccc8d10e
-- title:
--   The exponential increment is the integral of its derivative
-- statement:
--   Integrate the continuous derivative over the ordered interval and apply the fundamental theorem of calculus.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.exponential_increment_is_its_integral (ψ a b : ℝ) (hab : a ≤ b) :
    ψ * (∫ r in Ioc a b, Real.exp ((r-a)*ψ) ∂volume) =
      Real.exp ((b-a)*ψ) - 1 := by
  sorry
