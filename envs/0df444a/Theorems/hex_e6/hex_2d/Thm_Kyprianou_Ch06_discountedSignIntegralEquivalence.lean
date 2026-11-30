-- Prove2me | Theorems.hex_e6.hex_2d.Thm_Kyprianou_Ch06_discountedSignIntegralEquivalence
-- name    : Kyprianou.Ch06.discountedSignIntegralEquivalence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:44:45.000322+00:00
-- url     : https://prove2.me/theorems/e62d8f38-0491-5d67-9dd6-ed160a3b9d1c
-- title:
--   Discounted occupation and small-time divergence
-- statement:
--   The discounted reciprocal-time integral over the positive line diverges exactly when the undiscounted unit-interval integral diverges.
-- source:
--   Kyprianou (2006), Exercise 6.8

import Theorems.hex_1c.hex_d3.Thm_Kyprianou_Ch06_spitzerDiscountedIntegralDivergence
import Theorems.hex_cd.hex_31.Thm_Kyprianou_Ch06_spitzerDivergenceEquivalentToSmallTimeWithFiniteTail
import Theorems.hex_e8.hex_40.Thm_Kyprianou_Ch06_spitzerDiscountedTailFiniteENNReal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set Kyprianou.Ch06
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem discountedSignIntegralEquivalence (a : Real → ENNReal) (ha : Measurable a)
    (hb : ∀ t, a t≤1) :
    (∫⁻ t in Ioi (0:Real), ENNReal.ofReal (1/t)*
      (ENNReal.ofReal (Real.exp (-t))*a t) ∂volume)=⊤ ↔
    (∫⁻ t in Ioo (0:Real) 1, ENNReal.ofReal (1/t)*a t ∂volume)=⊤ := by
  sorry
end Kyprianou.Ch06
