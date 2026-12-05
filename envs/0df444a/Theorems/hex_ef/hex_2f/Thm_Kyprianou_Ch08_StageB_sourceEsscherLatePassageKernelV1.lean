-- Prove2me | Theorems.hex_ef.hex_2f.Thm_Kyprianou_Ch08_StageB_sourceEsscherLatePassageKernelV1
-- name    : Kyprianou.Ch08.StageB.sourceEsscherLatePassageKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:58:59.554873+00:00
-- url     : https://prove2.me/theorems/ef2fb78a-b4cc-53ad-8e6d-d6fd1c2667f0
-- title:
--   The actual late strict-upcrossing kernel for conditional Esscher limits
-- statement:
--   For a spectrally negative Lévy source, the events of no strict crossing by an observation time increase to cover almost every path. On such a selected past event the eventual upper crossing probability is the exponential kernel at the observed remaining gap. On the complementary event the strict clock is bounded by the observation time.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_df.hex_ec.Thm_Kyprianou_Ch08_StageB_sourceRestrictedFutureProductV1
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_37.hex_42.Thm_Kyprianou_Ch08_StageB_strictUpwardPassageAtDeterministicSplitV1
import Theorems.hex_43.hex_69.Thm_Kyprianou_Ch08_StageB_strictUpperCrossingDetectedOnDenseTimesV1
import Theorems.hex_ef.hex_ee.Thm_Kyprianou_Ch08_StageB_randomGapPassageProbabilityFromProductV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceEsscherLatePassageKernelV1 (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (F : Filtration ℝ≥0 mΩ) (hF : HasCompletedNaturalFiltration P D F)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[F t] A) :
    ∃ L : ℝ → Set Ω, Monotone L ∧
      (∀ a, NullMeasurableSet (L a) P) ∧
      ((⋃ a, L a) =ᵐ[P] univ) ∧
      (∀ a : ℝ, 0 ≤ a → ∀ᵐ ω ∂P,
        ω ∉ L a → tauPlus D.X a ω ≤ (t : WithTop ℝ≥0)) ∧
      (∀ a : ℝ, 0 ≤ a →
        P ((A ∩ L a) ∩ {ω | tauPlus D.X a ω ≠ ⊤}) =
          ∫⁻ ω in A ∩ L a, ENNReal.ofReal (Real.exp (-(Phi ψ 0 * (a - D.X t ω)))) ∂P) := by sorry
