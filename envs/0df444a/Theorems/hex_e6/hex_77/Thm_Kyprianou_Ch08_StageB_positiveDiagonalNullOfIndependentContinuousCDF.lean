-- Prove2me | Theorems.hex_e6.hex_77.Thm_Kyprianou_Ch08_StageB_positiveDiagonalNullOfIndependentContinuousCDF
-- name    : Kyprianou.Ch08.StageB.positiveDiagonalNullOfIndependentContinuousCDF
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:50:51.01973+00:00
-- url     : https://prove2.me/theorems/e677a196-0e84-57cf-baaf-538a13cdf746
-- title:
--   Independent reserve and depth do not tie on a positive continuous-CDF range
-- statement:
--   If the joint law of a reserve and depth is a product and the depth distribution function is continuous on positive values, then the probability that the two agree at a strictly positive reserve is zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Prod

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
set_option autoImplicit false

/-- Independent reserve and infimum depth cannot agree at a positive
    reserve when the depth CDF is continuous on the positive half-line. -/

theorem Kyprianou.Ch08.StageB.positiveDiagonalNullOfIndependentContinuousCDF {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Ω → ℝ × ℝ) (hD : Measurable D)
    (ν ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hLaw : P.map D = ν.prod ρ)
    (hC : ContinuousOn (cdf ρ) (Ioi (0 : ℝ))) :
    P {w | 0 < (D w).1 ∧ (D w).1 = (D w).2} = 0 := by sorry
