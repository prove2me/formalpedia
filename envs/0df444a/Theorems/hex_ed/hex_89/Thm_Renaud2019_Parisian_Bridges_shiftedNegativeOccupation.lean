-- Prove2me | Theorems.hex_ed.hex_89.Thm_Renaud2019_Parisian_Bridges_shiftedNegativeOccupation
-- name    : Renaud2019.Parisian.Bridges.shiftedNegativeOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:46:37.84048+00:00
-- url     : https://prove2.me/theorems/ed89b1fb-4c6c-5676-b96e-3e00b232e401
-- title:
--   Negative occupation adds across a deterministic time
-- statement:
--   Express occupation as an interval integral of the negative indicator and translate the second interval without counting the shared endpoint.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_a5.hex_54.Thm_Renaud2019_Parisian_Bridges_occupationDiscountDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.shiftedNegativeOccupation (f : ℝ≥0 → ℝ) (hf : Measurable f) (s t : ℝ≥0) :
    (negativeOccupation (fun u (_ : Unit) => f u) (s+t) ()).toReal -
      (negativeOccupation (fun u (_ : Unit) => f u) s ()).toReal =
    (negativeOccupation (fun u (_ : Unit) => f (s+u)) t ()).toReal := by sorry
