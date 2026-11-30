-- Prove2me | Theorems.hex_e5.hex_57.Thm_Kyprianou_Ch05_WorkerF_expWeightFiniteENN
-- name    : Kyprianou.Ch05.WorkerF.expWeightFiniteENN
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:46:27.820305+00:00
-- url     : https://prove2.me/theorems/e5573a73-dc41-4ad6-adcc-6b04ab72d0a0
-- title:
--   expWeightFiniteENN
-- statement:
--   Integral of a positive exponential weight on a finite positive interval.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.expWeightFiniteENN (b z : ℝ)
    (hb : 0 < b) (hz : 0 < z) :
    (∫⁻ v in Ioo (0 : ℝ) z, ENNReal.ofReal (b * Real.exp (-b*v))) =
      ENNReal.ofReal (1-Real.exp (-b*z))  := by
  sorry
