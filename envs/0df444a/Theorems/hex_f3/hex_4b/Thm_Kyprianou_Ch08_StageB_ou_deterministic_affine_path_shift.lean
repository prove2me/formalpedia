-- Prove2me | Theorems.hex_f3.hex_4b.Thm_Kyprianou_Ch08_StageB_ou_deterministic_affine_path_shift
-- name    : Kyprianou.Ch08.StageB.ou_deterministic_affine_path_shift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:29:51.094118+00:00
-- url     : https://prove2.me/theorems/f34b33f5-316a-5d83-b8df-d0909c218738
-- title:
--   Deterministic affine shift of the generalized OU path
-- statement:
--   The continuous-time OU formula at t splits into its earlier value at s times exp(−r(t−s)) and the same zero-start OU formula on shifted increments.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.ou_deterministic_affine_path_shift (f : ℝ → ℝ) (y r s t : ℝ) (hst : s ≤ t)
    (hF0 : IntervalIntegrable (fun u => r*Real.exp (r*u)*f u) volume 0 s)
    (hFt : IntervalIntegrable (fun u => r*Real.exp (r*u)*f u) volume s t) :
    Real.exp (-r*t) *
      (y + (Real.exp (r*t)*f t - ∫ u in (0:ℝ)..t, r*Real.exp (r*u)*f u)) =
    Real.exp (-r*(t-s)) * (Real.exp (-r*s) *
      (y + (Real.exp (r*s)*f s - ∫ u in (0:ℝ)..s, r*Real.exp (r*u)*f u))) +
    Real.exp (-r*(t-s)) *
      (Real.exp (r*(t-s))*(f t-f s) -
        ∫ u in (0:ℝ)..(t-s), r*Real.exp (r*u)*(f (s+u)-f s)) := by sorry
