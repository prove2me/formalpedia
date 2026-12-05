-- Prove2me | Theorems.hex_f8.hex_5b.Thm_Kyprianou_Ch08_StageB_source_normalized_ladder_drift_gaussian_half
-- name    : Kyprianou.Ch08.StageB.source_normalized_ladder_drift_gaussian_half
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:48:44.23012+00:00
-- url     : https://prove2.me/theorems/f85bfa12-0863-57fe-a31c-5b709bef3207
-- title:
--   Gaussian drift and normalization cancellation for the descending ladder exponent
-- statement:
--   Suppose the nonnegative-height killed ladder exponent equals a positive constant times ψ(β)/(β−Φ(0)) for real β>Φ(0). Then its spatial drift is that same constant times half the original source Gaussian variance. The ratio of ladder drift to the exponent is therefore independent of the local-time normalization.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_01.hex_7d.Thm_AvramDividend_Classical_levy_psi_quadratic_gaussian_limit_ws01f
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1

set_option autoImplicit false
open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch05

/-- Once the actual descending exponent is identified up to positive
local-time scale, its drift has the same scale. The scale cancels out of
the quotient used in the creeping transform. -/

theorem Kyprianou.Ch08.StageB.source_normalized_ladder_drift_gaussian_half {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (η d c : ℝ) (ν : Measure ℝ) (K : ℝ → ℝ)
    (hc : 0 < c) (hK : IsKilledLaplaceTriplet η d ν K)
    (hNorm : ∀ β : ℝ, Phi ψ 0 < β →
      K β = c * (ψ β / (β - Phi ψ 0))) :
    d = c * (D.gaussianCoefficient ^ 2 / 2) ∧
    ∀ β : ℝ, Phi ψ 0 < β →
      d / K β = (D.gaussianCoefficient ^ 2 / 2) * ((β - Phi ψ 0) / ψ β) := by sorry
