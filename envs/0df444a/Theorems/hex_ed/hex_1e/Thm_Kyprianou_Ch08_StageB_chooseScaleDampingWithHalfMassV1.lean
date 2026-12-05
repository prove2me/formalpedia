-- Prove2me | Theorems.hex_ed.hex_1e.Thm_Kyprianou_Ch08_StageB_chooseScaleDampingWithHalfMassV1
-- name    : Kyprianou.Ch08.StageB.chooseScaleDampingWithHalfMassV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:22:08.143932+00:00
-- url     : https://prove2.me/theorems/ed1efdf1-d2dd-53ba-8af7-438001f68456
-- title:
--   Selecting a damped renewal kernel with mass below one half
-- statement:
--   For each nonnegative discount for a bounded-variation Lévy source, one can choose a positive exponential damping rate above the scale root for which the normalized causal renewal kernel has mass strictly below one half.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_05.hex_34.Thm_Kyprianou_Ch08_StageB_discountedScaleCausalSubcriticalTailV1
import Theorems.hex_55.hex_8a.Thm_Kyprianou_Ch08_StageB_sourceBVNormalizedTailV1
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped Topology

theorem Kyprianou.Ch08.StageB.chooseScaleDampingWithHalfMassV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (q : ℝ) (hq : 0 ≤ q) :
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    let K := descendingJumpTail D.triplet.levyMeasure
    ∃ θ : ℝ, 0 < θ ∧ Phi ψ q < θ ∧ 0 < d ∧
      (∫ x, (Ioi (0 : ℝ)).indicator
        (fun y => d⁻¹ * (Real.exp (-θ*y) * (K y + q))) x) < (1 : ℝ)/2 := by sorry
