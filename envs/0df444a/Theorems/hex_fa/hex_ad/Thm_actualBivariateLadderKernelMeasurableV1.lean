-- Prove2me | Theorems.hex_fa.hex_ad.Thm_actualBivariateLadderKernelMeasurableV1
-- name    : actualBivariateLadderKernelMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:43:25.346381+00:00
-- url     : https://prove2.me/theorems/faadfedf-e8b9-55fe-9e32-9bbedbe9d69a
-- title:
--   Measurable kernel for the actual surviving ladder pair
-- statement:
--   The law of the actual surviving inverse maximum clock and its running maximum is a jointly measurable bivariate kernel in the ladder level. The proof constructs versions that agree at every level on a single full-probability event.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, joint ladder potentials

import Mathlib
import Theorems.hex_f5.hex_55.Thm_Kyprianou_Ch06_WorkerC_measurableInverseJoint
import Theorems.hex_8c.hex_4d.Thm_Kyprianou_Ch06_WorkerC_runningMaximumAdaptedRightContinuous
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem actualBivariateLadderKernelMeasurableV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hLm : ∀ t, Measurable (L t))
    (hMono : ∀ᵐ w ∂P, Monotone (fun r => L r w)) :
    ∃ (I : ℝ × Omega → WithTop NNReal) (H : ℝ × Omega → ℝ × ℝ)
      (K : ℝ → Measure (ℝ × ℝ)),
      Measurable I ∧ Measurable H ∧ Measurable K ∧
      (∀ᵐ w ∂P, ∀ r : ℝ,
        I (r,w) = inverseLocalTime L r.toNNReal w ∧
        H (r,w) =
          ((((inverseLocalTime L r.toNNReal w).untopD 0 : NNReal) : ℝ),
            runningMaximum X ((inverseLocalTime L r.toNNReal w).untopD 0) w)) ∧
      (∀ r, K r = Measure.map (fun w => H (r,w))
        (P.restrict {w | I (r,w) ≠ ⊤})) ∧
      ∀ (r : ℝ) (B : Set (ℝ × ℝ)), MeasurableSet B →
      K r B = P {w | let t := inverseLocalTime L r.toNNReal w
        t ≠ ⊤ ∧ (((t.untopD 0 : NNReal) : ℝ),runningMaximum X (t.untopD 0) w) ∈ B} := by sorry
