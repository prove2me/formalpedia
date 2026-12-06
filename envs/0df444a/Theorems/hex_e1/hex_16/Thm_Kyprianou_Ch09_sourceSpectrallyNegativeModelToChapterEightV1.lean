-- Prove2me | Theorems.hex_e1.hex_16.Thm_Kyprianou_Ch09_sourceSpectrallyNegativeModelToChapterEightV1
-- name    : Kyprianou.Ch09.sourceSpectrallyNegativeModelToChapterEightV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:55:08.43496+00:00
-- url     : https://prove2.me/theorems/e1166fa7-ee54-5deb-bda0-2c2815c2a2f6
-- title:
--   The actual Chapter 9 spectrally negative source gives the Chapter 8 model
-- statement:
--   A Chapter 9 source process without positive jumps that is not almost surely antitone has the Chapter 8 model on the same sample space, using exactly the original physical process and its supplied Laplace exponent.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_04.hex_47.Thm_Kyprianou_Ch06_WorkerA_realLevyTripletExists
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
import Theorems.hex_5b.hex_d4.Thm_Kyprianou_Ch09_sourceJointEverywhereCadlagModificationV1
import Theorems.hex_08.hex_37.Thm_Kyprianou_Ch09_sourceNoPositiveJumpsGivesNegativeTripletV1
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The Chapter 8 actual spectrally negative model can be recovered from
the original Chapter 9 paths, with no bounded-variation assumption. -/

theorem Kyprianou.Ch09.sourceSpectrallyNegativeModelToChapterEightV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (ψ : ℝ → ℝ) (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (hSN : Kyprianou.Ch09.B1.HasNoPositiveJumps P X)
    (hψ : Kyprianou.Ch09.B1.HasLaplaceExponent P X ψ)
    (hNA : ¬ (∀ᵐ w ∂P, Antitone (fun t : ℝ≥0 => X t w))) :
    ∃ D : Kyprianou.Ch08.SpectrallyNegativeModel Ω P,
      D.X = X ∧
      Kyprianou.Ch08.IsLaplaceExponent (Kyprianou.Ch08.SpectrallyNegativeModel.toData P D) ψ := by sorry
