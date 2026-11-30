-- Prove2me | Theorems.hex_dc.hex_79.Thm_Kyprianou_Ch05_WorkerF_finiteTailAntitone
-- name    : Kyprianou.Ch05.WorkerF.finiteTailAntitone
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:08:52.523306+00:00
-- url     : https://prove2.me/theorems/dc799ffc-965c-5bfc-9d32-f16a761e809a
-- title:
--   finiteTailAntitone
-- statement:
--   Monotonicity of the strict tail follows from inclusion and finiteness.
-- source:
--   Kyprianou (2006), Exercise 5.8, strict-tail integration and limits

import Mathlib
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.finiteTailAntitone
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Antitone (fun x : ℝ => (μ (Ioi x)).toReal) := by
  sorry
