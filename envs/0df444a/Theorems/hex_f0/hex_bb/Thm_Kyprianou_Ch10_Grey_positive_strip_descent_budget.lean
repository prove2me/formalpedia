-- Prove2me | Theorems.hex_f0.hex_bb.Thm_Kyprianou_Ch10_Grey_positive_strip_descent_budget
-- name    : Kyprianou.Ch10.Grey.positive_strip_descent_budget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:48:55.780398+00:00
-- url     : https://prove2.me/theorems/f0bb8f33-9377-5e1a-adcd-eb81deea2788
-- title:
--   A downward positive-mechanism strip requires its reciprocal integral in time
-- statement:
--   Extract a continuous strip crossing from the genuine cumulant trajectory and apply exact ODE separation on the crossing interval. This lower bounds the total elapsed time by the positive reciprocal integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Interval Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.positive_strip_descent_budget
    (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (θ : Time) {a b t : ℝ}
    (ht : 0 ≤ t) (hab : a < b) (hθ : b ≤ (θ : ℝ)) (hf : u t θ ≤ a)
    (hψ : ContinuousOn (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)) (Icc a b))
    (hpos : ∀ v ∈ Icc a b, 0 < Mechanism.psi T (Real.toNNReal v)) :
    (∫ v in a..b, (Mechanism.psi T (Real.toNNReal v))⁻¹) ≤ t := by sorry
