-- Prove2me | Theorems.hex_f5.hex_e9.Thm_Kyprianou_Ch10_Parallel_flow_average_derivative_within
-- name    : Kyprianou.Ch10.Parallel.flow_average_derivative_within
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:05:51.615478+00:00
-- url     : https://prove2.me/theorems/f5e96d06-b0e3-59db-98ea-11c94763fe4c
-- title:
--   Composition averages yield a time derivative on the nonnegative half-line
-- statement:
--   A continuous flow whose nondegenerate scalar transform is a moving average is differentiable on the time half-line.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Parallel.flow_average_derivative_within {u : ℝ → ℝ} {V : ℝ → ℝ} {t d : ℝ}
    (ht : 0 ≤ t) (hu : Continuous u) (hV : HasDerivAt V d (u t))
    (hd : d ≠ 0)
    (havg : ∀ s : ℝ, 0 ≤ s → V (u s) = ∫ r in s..s + 1, u r) :
    HasDerivWithinAt u ((u (t + 1) - u t) / d) (Ici 0) t := by sorry
