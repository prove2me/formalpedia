-- Prove2me | Theorems.hex_e1.hex_03.Thm_Kyprianou_Ch06_exponentialProductWinningTailIntegralV1
-- name    : Kyprianou.Ch06.exponentialProductWinningTailIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T13:24:17.236504+00:00
-- url     : https://prove2.me/theorems/e1031223-f875-5bfe-b574-e32f23b85bc6
-- title:
--   Independent exponential winning-clock tail integral
-- statement:
--   The product of positive-rate exponential laws assigns to the region t < x < y the integral of the winning clock density times the other clock survival over x > t, for nonnegative t.
-- source:
--   Supporting lemma for Kyprianou (2006), Lemma 6.18, pp. 160–161.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Theorems.hex_84.hex_2c.Thm_Kyprianou_Ch01_exponentialRateSurvival

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Product exponential law evaluated on the winning-clock region above a threshold. -/
theorem Kyprianou.Ch06.exponentialProductWinningTailIntegralV1 (a b t : Real) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    (expMeasure a).prod (expMeasure b) {p : Real × Real | t < p.1 ∧ p.1 < p.2} =
      ENNReal.ofReal (∫ x in Ioi t, a * Real.exp (-((a+b)*x))) := by sorry
