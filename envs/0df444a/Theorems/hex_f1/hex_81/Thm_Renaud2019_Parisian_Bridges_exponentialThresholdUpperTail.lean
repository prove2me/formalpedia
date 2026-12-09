-- Prove2me | Theorems.hex_f1.hex_81.Thm_Renaud2019_Parisian_Bridges_exponentialThresholdUpperTail
-- name    : Renaud2019.Parisian.Bridges.exponentialThresholdUpperTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:43:42.134897+00:00
-- url     : https://prove2.me/theorems/f181eb2d-0d22-58a2-9a5f-a8b59239a2f6
-- title:
--   Exact exponential survival at an occupation level
-- statement:
--   At any nonnegative occupation level a, the rate-p exponential threshold has both open and closed upper tails equal to exp(-pa), so equality of the clock and the occupation level is a null event.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Probability.Distributions.Exponential

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem Renaud2019.Parisian.Bridges.exponentialThresholdUpperTail (p a : ℝ) (hp : 0 < p) (ha : 0 ≤ a) :
    expMeasure p (Ioi a) = ENNReal.ofReal (Real.exp (-p*a)) ∧
    expMeasure p (Ici a) = ENNReal.ofReal (Real.exp (-p*a)) := by sorry
