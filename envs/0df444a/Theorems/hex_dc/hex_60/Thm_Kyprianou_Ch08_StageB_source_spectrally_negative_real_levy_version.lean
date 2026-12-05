-- Prove2me | Theorems.hex_dc.hex_60.Thm_Kyprianou_Ch08_StageB_source_spectrally_negative_real_levy_version
-- name    : Kyprianou.Ch08.StageB.source_spectrally_negative_real_levy_version
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:28:27.845206+00:00
-- url     : https://prove2.me/theorems/dc6049b0-331c-599e-b723-4b1baf40159a
-- title:
--   Measurable real Lévy representative with the exact Chapter 8 triplet
-- statement:
--   On the original probability space, a Chapter 8 spectrally negative model admits a measurable real Lévy version agreeing with the original path at every time outside one null set. Its drift, Gaussian variance and Lévy measure are exactly those of the original Chapter 8 characteristic triplet, with the same unit truncation.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_74.hex_95.Def_Kyprianou_Ch08_Exercise86_v3
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch06
set_option autoImplicit false

open Kyprianou.Ch08.StageB

/-- The measurable Chapter 6 representative has the same paths outside one
null set and exactly the triplet carried by the Chapter 8 source. -/

theorem Kyprianou.Ch08.StageB.source_spectrally_negative_real_levy_version {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) :
    ∃ X : ℝ≥0 → Ω → ℝ,
      (∀ᵐ ω ∂P, ∀ t, X t ω = D.X t ω) ∧
      IsRealLevyProcess P X ∧
      IsLevyKhintchineTriplet P X D.triplet.drift
        D.triplet.gaussianVariance D.triplet.levyMeasure := by sorry
