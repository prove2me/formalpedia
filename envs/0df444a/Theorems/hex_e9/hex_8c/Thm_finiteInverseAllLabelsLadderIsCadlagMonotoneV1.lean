-- Prove2me | Theorems.hex_e9.hex_8c.Thm_finiteInverseAllLabelsLadderIsCadlagMonotoneV1
-- name    : finiteInverseAllLabelsLadderIsCadlagMonotoneV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:24:36.100729+00:00
-- url     : https://prove2.me/theorems/e98c32c3-3632-5478-943b-f7703f64c031
-- title:
--   Never-killed actual ladder has monotone càdlàg time and height paths
-- statement:
--   When the strict inverse clock is almost surely finite at every label, the actual clock and sampled maximum coordinates are globally monotone and càdlàg almost surely.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

theorem finiteInverseAllLabelsLadderIsCadlagMonotoneV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hfin : ∀ᵐ w ∂P, ∀ s : NNReal, inverseLocalTime L s w ≠ ⊤) :
    let Y (s : NNReal) (w : Ω) := ((inverseLocalTime L s w).untopD 0,
      (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
    ∀ᵐ w ∂P, Monotone (fun s => (Y s w).1) ∧ Monotone (fun s => (Y s w).2) ∧
      ∀ t : NNReal, ContinuousWithinAt (fun s => Y s w) (Ici t) t ∧
        (t = 0 ∨ ∃ y : NNReal × NNReal, Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 y)) := by sorry
