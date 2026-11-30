-- Prove2me | Theorems.hex_fb.hex_3f.Thm_Kyprianou_Ch05_WorkerF_exponentialKernelDensityMeasurable
-- name    : Kyprianou.Ch05.WorkerF.exponentialKernelDensityMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T22:38:07.250144+00:00
-- url     : https://prove2.me/theorems/fb3fe08c-69a9-5b04-b158-2ce93af2a9bb
-- title:
--   exponentialKernelDensityMeasurable
-- statement:
--   The full weighted jump-kernel density is measurable.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.ConditionalProbability
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.exponentialKernelDensityMeasurable
    (Pi : Measure ℝ) (a η : ℝ) :
    Measurable (fun v : ℝ =>
      ENNReal.ofReal (a * Real.exp (-a*v) / η) *
        (∫⁻ z in Ioi v, ENNReal.ofReal (Real.exp (a*z)) ∂Pi))  := by
  sorry
