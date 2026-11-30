-- Prove2me | Theorems.hex_e0.hex_53.Thm_Kyprianou_Ch05_WorkerF_positivePartLaplaceFromFull
-- name    : Kyprianou.Ch05.WorkerF.positivePartLaplaceFromFull
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:29:19.607574+00:00
-- url     : https://prove2.me/theorems/e053c158-110d-4aca-be91-dac08ead1b4a
-- title:
--   positivePartLaplaceFromFull
-- statement:
--   Subtract the zero atom from the full Laplace integral of a finite measure supported on the nonnegative half-line.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.positivePartLaplaceFromFull
    (G : Measure ℝ) [IsFiniteMeasure G] (b : ℝ) (hb : 0 ≤ b)
    (hs : G (Iio 0) = 0) (l m : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (ha : G {0} = ENNReal.ofReal m)
    (hL : (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂G) = ENNReal.ofReal l) :
    (∫ z in Ioi (0 : ℝ), Real.exp (-b*z) ∂G) = l - m := by
  sorry
