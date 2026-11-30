-- Prove2me | Theorems.hex_de.hex_ed.Thm_Kyprianou_Ch06_WorkerC1_rawClockFromMeshEpochLimits
-- name    : Kyprianou.Ch06.WorkerC1.rawClockFromMeshEpochLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:13:21.868142+00:00
-- url     : https://prove2.me/theorems/deedd446-cd08-4e93-9c88-1b32370d5069
-- title:
--   Measurable raw clock from limits of finite greedy mesh prefixes
-- statement:
--   Measurable raw mesh epochs determine a coordinatewise measurable clock functional which agrees with any finite pointwise limit of the weighted finite prefix lengths on paths satisfying the prefix property.
-- source:
--   Regenerative local-time mesh approximation.

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.rawClockFromMeshEpochLimits
    {Z : Type} [MeasurableSpace Z]
    (H : Nat → Nat → Z → WithTop NNReal)
    (hH : ∀ n i, Measurable (H n i)) (c : Nat → NNReal) :
    ∃ G : Z → NNReal → NNReal,
      (∀ t, Measurable (fun z => G z t)) ∧
      ∀ (z : Z) (t : NNReal) (N : Nat → Nat) (l : NNReal),
        (∀ n i, H n i z ≤ (t : WithTop NNReal) ↔ i < N n) →
        Tendsto (fun n => c n * (N n : NNReal)) atTop (nhds l) →
        G z t = l := by
  sorry
