-- Prove2me | Theorems.hex_f8.hex_76.Thm_continuousAdmissibleClockScalarRegenerationV1
-- name    : continuousAdmissibleClockScalarRegenerationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:11:26.196468+00:00
-- url     : https://prove2.me/theorems/f8768181-057c-5eef-b60a-04b00538eca0
-- title:
--   Scalar inverse time regenerates under a bare admissible clock
-- statement:
--   For a continuous admissible maximum clock, on survival the scalar inverse time is independent of the sequence of future inverse-time increments, whose defective law is the original inverse-time law. No adaptation of the Lévy position to the supplied clock filtration is required.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_3d.hex_c7.Thm_Kyprianou_Ch06_WorkerC_continuousInverseSequenceRegenerationWithoutCompleteness
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped Topology NNReal ENNReal
set_option autoImplicit false

theorem continuousAdmissibleClockScalarRegenerationV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    let τ (s : NNReal) (w : Ω) := inverseLocalTime L s w
    let R (s : NNReal) (w : Ω) := (τ s w).untopD 0
    ∀ s : NNReal, ∀ A : Set NNReal, MeasurableSet A →
      ∀ q : Nat → NNReal, ∀ B : Set (Nat → WithTop NNReal), MeasurableSet B →
      P {w | τ s w ≠ ⊤ ∧ R s w ∈ A ∧
        (fun n => if τ (s+q n) w = ⊤ then ⊤ else (↑(R (s+q n) w - R s w): WithTop NNReal)) ∈ B} =
        P {w | τ s w ≠ ⊤ ∧ R s w ∈ A} * P {w | (fun n => τ (q n) w) ∈ B} := by sorry
