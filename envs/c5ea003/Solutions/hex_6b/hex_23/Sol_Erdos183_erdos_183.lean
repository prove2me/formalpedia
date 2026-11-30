-- Prove2me | solution 1 for Erdos183.erdos_183
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-08-04T00:36:18.191778+00:00
-- url     : https://prove2.me/submissions/73a17878-35d2-4999-9eb6-b8a7619f37cc

import Definitions.hex_6b.hex_10.Def_erdos183_core
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Theorems.hex_14.hex_73.Thm_Erdos183_divergentRamseyRoot

open Filter Finset SimpleGraph
open scoped Topology

open Erdos183

theorem solution :
    Filter.Tendsto
      (fun k : ℕ =>
        (triangleRamseyNumber k : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      atTop atTop := by
  exact divergentRamseyRoot
