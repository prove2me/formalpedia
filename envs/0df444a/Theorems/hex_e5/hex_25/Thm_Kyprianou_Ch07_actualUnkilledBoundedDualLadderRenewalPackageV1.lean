-- Prove2me | Theorems.hex_e5.hex_25.Thm_Kyprianou_Ch07_actualUnkilledBoundedDualLadderRenewalPackageV1
-- name    : Kyprianou.Ch07.actualUnkilledBoundedDualLadderRenewalPackageV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T17:43:02.457387+00:00
-- url     : https://prove2.me/theorems/e5254dbc-5c1e-5639-948a-1f485afa6354
-- title:
--   Actual unkilled dual ladder triplets and reciprocal renewal potentials
-- statement:
--   For a two-sided regular noncompound Lévy process with bounded jumps and almost surely unbounded positive and negative ranges, construct both actual ladder height triplets and their renewal potentials. The killings vanish, jump heights are unit-bounded, the first moments are finite, the positive exponents are strictly positive, and both potentials have nonnegative support and reciprocal Laplace transforms. The ladder drifts characterize creeping and both inverse Vigon identities hold.

import Mathlib
import Theorems.hex_75.hex_31.Thm_Kyprianou_Ch07_actualRegularLaddersNormalizedBoundaryV1
import Theorems.hex_9f.hex_14.Thm_actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
import Theorems.hex_87.hex_32.Thm_Kyprianou_Ch06_WorkerC_ladderUnboundedSupremumLaw
import Theorems.hex_26.hex_a7.Thm_Kyprianou_Ch06_closedRightHalfPlaneIdentity
import Theorems.hex_3e.hex_34.Thm_Kyprianou_Ch02_subordinatorExponentComplexLaplaceAnalyticV1
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Theorems.hex_4f.hex_87.Thm_Kyprianou_Ch07_positiveAscendingDriftImpliesCreeping
import Theorems.hex_46.hex_62.Thm_Kyprianou_Ch07_creepingImpliesPositiveAscendingDrift
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
import Theorems.hex_49.hex_7c.Thm_Kyprianou_Ch07_actualLadderTripletZeroKillingFromUnboundedSupremumV1
import Theorems.hex_28.hex_2a.Thm_Kyprianou_Ch07_inverseVigonUnitSupportFiniteHeightMomentV1
import Theorems.hex_43.hex_4b.Thm_actualAscendingHeightExponentPositiveFromNoncompoundV1
import Theorems.hex_b1.hex_75.Thm_actualScalarRenewalPotentialLaplaceFromTimeTestsV1
import Theorems.hex_23.hex_25.Thm_realLevyRunningMaximumPathwiseControlsV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.actualUnkilledBoundedDualLadderRenewalPackageV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (ψ : ℝ → ℂ)
    (b σ : ℝ) (sigma2 : NNReal) (Pi PiD : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hNC : ¬ IsCompoundPoissonProcess P X)
    (hND : ¬ IsCompoundPoissonProcess P (fun t w => -X t w))
    (hU : IsRegularFor P X 0 (Ici 0))
    (hD : IsRegularFor P (fun t w => -X t w) 0 (Ici 0))
    (hPi : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hPiD : IsLevyKhintchineTriplet P (fun t w => -X t w) σ sigma2 PiD)
    (hS : Pi (Ioi 1) = 0) (hSD : PiD (Ioi 1) = 0)
    (hUnb : P {w | BddAbove (range (fun t : NNReal => X t w))} = 0)
    (hUnbD : P {w | BddAbove (range (fun t : NNReal => -X t w))} = 0)
    (hψ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * ((θ*X t w : ℝ) : ℂ)) ∂P) =
        Complex.exp (-((t:ℝ):ℂ)*ψ θ)) :
    ∃ (d e : ℝ) (ν μ U W : Measure ℝ) (φ χ : ℝ → ℝ),
      IsKilledLaplaceTriplet 0 d ν φ ∧ IsKilledLaplaceTriplet 0 e μ χ ∧
      (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal x ∂ν) < ⊤ ∧
      (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal x ∂μ) < ⊤ ∧
      ν (Ioi 1) = 0 ∧ μ (Ioi 1) = 0 ∧
      (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 ↔ 0 < d) ∧
      (0 < creepingProbability P (fun t w => -X t w) (fun _ => (⊤ : WithTop NNReal)) 1 ↔ 0 < e) ∧
      (∀ q : ℝ, 0 < q → 0 < φ q) ∧
      (∀ q : ℝ, 0 < q → 0 < χ q) ∧
      U (Iio 0) = 0 ∧ W (Iio 0) = 0 ∧
      (∀ q : ℝ, 0 < q → (∫⁻ z, ENNReal.ofReal (Real.exp (-q*z)) ∂U) = (ENNReal.ofReal (φ q))⁻¹) ∧
      (∀ q : ℝ, 0 < q → (∫⁻ z, ENNReal.ofReal (Real.exp (-q*z)) ∂W) = (ENNReal.ofReal (χ q))⁻¹) ∧
      (∀ y : ℝ, 0 < y → 0 < U (Icc 0 y)) ∧
      (∀ y : ℝ, 0 < y → 0 < W (Icc 0 y)) ∧
      (∀ y : ℝ, 0 < y → ν (Ioi y) = ∫⁻ z : ℝ in Ici 0, Pi (Ioi (y+z)) ∂W) ∧
      (∀ y : ℝ, 0 < y → μ (Ioi y) = ∫⁻ z : ℝ in Ici 0, PiD (Ioi (y+z)) ∂U) := by sorry
