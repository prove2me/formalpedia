-- Prove2me | Theorems.hex_ef.hex_db.Thm_Kyprianou_Ch05_WorkerF_jumpKernelFiniteActivityBound
-- name    : Kyprianou.Ch05.WorkerF.jumpKernelFiniteActivityBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:22:31.710222+00:00
-- url     : https://prove2.me/theorems/efdb1a16-e77c-47aa-bf3b-7e7d14d74230
-- title:
--   jumpKernelFiniteActivityBound
-- statement:
--   Bound the positive-jump passage kernel by the total positive jump mass times the potential mass of the admissible lower interval.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.WorkerF.jumpKernelFiniteActivityBound
    (V Pi : Measure ℝ) (x : ℝ) :
    jumpPotentialKernel V Pi x (Ioi 0) (Icc 0 x) ≤ Pi (Ioi 0) * V (Icc 0 x) := by
  sorry
