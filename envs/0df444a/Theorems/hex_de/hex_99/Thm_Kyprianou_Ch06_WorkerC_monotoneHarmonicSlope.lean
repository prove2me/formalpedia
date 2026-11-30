-- Prove2me | Theorems.hex_de.hex_99.Thm_Kyprianou_Ch06_WorkerC_monotoneHarmonicSlope
-- name    : Kyprianou.Ch06.WorkerC.monotoneHarmonicSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:45:53.808359+00:00
-- url     : https://prove2.me/theorems/de99eded-6916-5124-bd4a-eb868e1d0482
-- title:
--   Reciprocal-integer slope convergence for locally monotone functions
-- statement:
--   For a nonnegative function monotone on a positive initial interval, convergence of the ratio at reciprocal integer times implies convergence of the full right slope.
-- source:
--   Kyprianou Chapter 6, Corollary 6.11

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- For a nonnegative locally monotone function, convergence of the
slope at reciprocal integer times determines the full right slope. -/

theorem Kyprianou.Ch06.WorkerC.monotoneHarmonicSlope (f : NNReal → NNReal) (a delta : NNReal) (hd : 0 < delta)
    (hm : MonotoneOn f (Iio delta))
    (h : Tendsto (fun n : Nat => f (1/((n : NNReal)+1))/(1/((n : NNReal)+1)))
      atTop (nhds a)) :
    Tendsto (fun t : NNReal => f t/t) (nhdsWithin 0 (Ioi 0)) (nhds a) := by
  sorry
