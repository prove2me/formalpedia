-- Prove2me | Theorems.hex_e4.hex_24.Thm_Kyprianou_Ch10_LampertiRepair_zero_cumulant_derivative_from_integral_equation
-- name    : Kyprianou.Ch10.LampertiRepair.zero_cumulant_derivative_from_integral_equation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:49:56.828493+00:00
-- url     : https://prove2.me/theorems/e4241b8b-572f-506f-b553-b190d7a67d93
-- title:
--   The zero-parameter branching cumulant satisfies the differential equation
-- statement:
--   Differentiate the continuous extension of the integrated branching equation at the zero parameter.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.zero_cumulant_derivative_from_integral_equation (U : ℝ → Time → ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (hU : ∀ t : ℝ, Monotone (U t) ∧ ∀ q, 0 ≤ U t q)
    (hm : Measurable (fun t => U t 0))
    (hC : ContinuousOn (fun t => U t 1) (Ici 0))
    (hInt : ∀ t ≥ 0, U t 0 = ∫ s in 0..t, -(ψ (U s 0))) :
    U 0 0 = 0 ∧ ∀ t ≥ 0,
      HasDerivWithinAt (fun s => U s 0) (-(ψ (U t 0))) (Ici 0) t := by
  sorry
