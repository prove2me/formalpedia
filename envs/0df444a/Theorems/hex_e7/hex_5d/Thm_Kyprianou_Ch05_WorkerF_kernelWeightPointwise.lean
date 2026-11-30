-- Prove2me | Theorems.hex_e7.hex_5d.Thm_Kyprianou_Ch05_WorkerF_kernelWeightPointwise
-- name    : Kyprianou.Ch05.WorkerF.kernelWeightPointwise
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:42:20.732229+00:00
-- url     : https://prove2.me/theorems/e75de586-be30-5a1c-b9d1-def986ac8208
-- title:
--   kernelWeightPointwise
-- statement:
--   Rewrite a weighted exponential kernel as a constant times a single exponential weight.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.kernelWeightPointwise
    (a b v : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    ENNReal.ofReal (a * Real.exp (-a*v)) *
      ENNReal.ofReal (Real.exp (-b*v)) =
      ENNReal.ofReal (a/(a+b)) *
        ENNReal.ofReal ((a+b)*Real.exp (-(a+b)*v))  := by
  sorry
