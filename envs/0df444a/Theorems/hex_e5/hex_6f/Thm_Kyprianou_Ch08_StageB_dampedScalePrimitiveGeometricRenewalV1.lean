-- Prove2me | Theorems.hex_e5.hex_6f.Thm_Kyprianou_Ch08_StageB_dampedScalePrimitiveGeometricRenewalV1
-- name    : Kyprianou.Ch08.StageB.dampedScalePrimitiveGeometricRenewalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:20:24.508033+00:00
-- url     : https://prove2.me/theorems/e56ff6d8-5dde-5621-9f70-e3e42a9b1d18
-- title:
--   Finite damped renewal representation at arbitrary nonnegative scale discount
-- statement:
--   For a spectrally negative bounded-variation source, choose a damping rate above the scale root. Multiply its damped scale plus damping times its primitive by physical drift. The result is pointwise the cumulative of the finite geometric renewal measure of the damped descending jump tail plus the discount. This holds even at zero discount and without a positive drift-to-infinity assumption.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Theorems.hex_05.hex_34.Thm_Kyprianou_Ch08_StageB_discountedScaleCausalSubcriticalTailV1
import Theorems.hex_22.hex_6d.Thm_Kyprianou_Ch08_StageB_normalisedTiltedScalePrimitiveLaplaceV1
import Theorems.hex_76.hex_bc.Thm_Kyprianou_Ch08_StageB_positiveScalePrimitiveContinuousV1
import Theorems.hex_5d.hex_9e.Thm_Kyprianou_Ch08_StageB_descendingRenewalSeriesBothTransformsV1
import Theorems.hex_a8.hex_c7.Thm_Kyprianou_Ch08_StageB_finiteMeasureScaleCdfIdentificationV1
import Theorems.hex_3a.hex_58.Thm_Kyprianou_Ch08_StageB_finiteMeasureCdfPointwiseFromLaplaceV1
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.dampedScalePrimitiveGeometricRenewalV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ W : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (q θ : ℝ) (hq : 0 ≤ q) (hθ : 0 < θ) (hΦ : Phi ψ q < θ)
    (hW : IsQScale ψ q W) :
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    let K := descendingJumpTail D.triplet.levyMeasure
    let κ := (Ioi (0 : ℝ)).indicator (fun x => d⁻¹ * (Real.exp (-θ*x) * (K x + q)))
    let ν := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (κ x))
    let F := fun x : ℝ => Real.exp (-θ*x) * W x
    let U := fun x : ℝ => d * (F x + θ * ∫ y in (0 : ℝ)..x, F y)
    ∃ m : Measure ℝ, m univ ≠ ⊤ ∧ IsScaleMeasure U m ∧
      (∀ x : ℝ, 0 ≤ x → U x = (m (Iic x)).toReal) ∧
      (∀ A : Set ℝ, MeasurableSet A → m A = ∑' n : ℕ, measureConvolvePow ν n A) := by sorry
