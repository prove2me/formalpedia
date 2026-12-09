-- Prove2me | Theorems.hex_e9.hex_81.Thm_Noba2021_Bridges_stoppedObservableFutureJoint
-- name    : Noba2021.Bridges.stoppedObservableFutureJoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:21:05.790249+00:00
-- url     : https://prove2.me/theorems/e9818097-b398-5428-8844-5bf063063465
-- title:
--   Stopped observables and the complete future Lévy path have product law
-- statement:
--   Derive the weighted restart law on measurable rectangles from the exact extended strong Markov property.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_f2.hex_15.Thm_Kyprianou_Ch04_ito43_levy_joint_version
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedObservableFutureJoint {Ω A : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace A] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (U : Ω → A) (hU : Measurable[hτ.measurableSpace] U) :
    let S := {ω | τ ω ≠ ⊤}
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    let V (ω : Ω) (t : ℝ≥0) := M.X (s ω+t) ω-M.X (s ω) ω
    let m := P.restrict S
    AEMeasurable V P ∧
    Measure.map (fun ω => (U ω,V ω)) m =
      (Measure.map U m).prod (Measure.map (fun ω t => M.X t ω) P) := by sorry
