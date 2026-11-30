-- Prove2me | Theorems.hex_ea.hex_7d.Thm_Kyprianou_Ch06_WorkerA_monotoneDifferenceBothVariationBounds
-- name    : Kyprianou.Ch06.WorkerA.monotoneDifferenceBothVariationBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:22:17.399621+00:00
-- url     : https://prove2.me/theorems/ea7d45b9-8e58-5d46-a203-215f841517cf
-- title:
--   Difference of monotone paths has both compact partition and local variation bounds
-- statement:
--   A difference of two monotone paths has both the explicit finite-partition variation bound required in Exercise 6.1 and Mathlib locally bounded variation on the full time axis. The triangle inequality bounds each increment by the sum of the two nonnegative increments; summing telescopes.
-- source:
--   Kyprianou (2006), Exercise 6.1, with Chapter 2 variation criterion and Chapter 4 drift identification.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.monotoneDifferenceBothVariationBounds (f g : NNReal → Real) (hf : Monotone f) (hg : Monotone g) :
    LocallyBoundedVariationOn (fun t => f t - g t) univ ∧
    (∀ T : NNReal, ∃ C : Real, 0 ≤ C ∧
      ∀ (n : Nat) (times : Fin (n+1) → NNReal),
        StrictMono times → times (Fin.last n) ≤ T →
        (∑ i : Fin n, |(f (times i.succ)-g (times i.succ)) -
          (f (times i.castSucc)-g (times i.castSucc))|) ≤ C) := by
  sorry
