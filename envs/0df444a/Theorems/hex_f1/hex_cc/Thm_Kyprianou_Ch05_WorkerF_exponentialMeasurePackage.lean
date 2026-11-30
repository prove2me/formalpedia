-- Prove2me | Theorems.hex_f1.hex_cc.Thm_Kyprianou_Ch05_WorkerF_exponentialMeasurePackage
-- name    : Kyprianou.Ch05.WorkerF.exponentialMeasurePackage
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:53:04.247928+00:00
-- url     : https://prove2.me/theorems/f1ccdeec-b14e-5a5d-9a2e-46bd0fffef0c
-- title:
--   exponentialMeasurePackage
-- statement:
--   Construct the exponential probability measure and evaluate its positive tails and Laplace transforms.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.exponentialMeasurePackage
    (a : ℝ) (ha : 0 < a) :
    ∃ E : Measure ℝ, IsProbabilityMeasure E ∧ E (Iio 0) = 0 ∧
      (∀ u : ℝ, E {u} = 0) ∧
      (∀ u : ℝ, 0 ≤ u → E (Ioi u) = ENNReal.ofReal (Real.exp (-a*u))) ∧
      (∀ b : ℝ, 0 ≤ b →
        (∫⁻ v, ENNReal.ofReal (Real.exp (-b*v)) ∂E) = ENNReal.ofReal (a/(a+b))) := by
  sorry
