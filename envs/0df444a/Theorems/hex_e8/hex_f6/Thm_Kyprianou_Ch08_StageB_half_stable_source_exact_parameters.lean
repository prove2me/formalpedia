-- Prove2me | Theorems.hex_e8.hex_f6.Thm_Kyprianou_Ch08_StageB_half_stable_source_exact_parameters
-- name    : Kyprianou.Ch08.StageB.half_stable_source_exact_parameters
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:05:14.511068+00:00
-- url     : https://prove2.me/theorems/e8f6689f-d44f-59be-a6e3-50c3374e077e
-- title:
--   Zero root, right slope and actual drift of the half-stable clock difference
-- statement:
--   If a bounded-variation Chapter 8 source has Laplace exponent θ minus the square root of 2θ for nonnegative θ, its largest zero root is two, its right slope there is one half, and its physical drift is one.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_0b.hex_13.Thm_Kyprianou_Ch08_StageB_half_stable_difference_zero_root_slope
import Theorems.hex_9c.hex_5e.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_bv_slope
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The half-stable difference's root, right slope and physical
bounded-variation drift are invariant under using an equivalent
Laplace exponent on the nonnegative half-line. -/

theorem Kyprianou.Ch08.StageB.half_stable_source_exact_parameters {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (hE : ∀ β : ℝ, 0 ≤ β → ψ β = β - Real.sqrt (2 * β)) :
    Phi ψ 0 = 2 ∧ selectedRightSlope ψ (Phi ψ 0) = 1/2 ∧
      bvDrift (-D.triplet.drift) D.triplet.levyMeasure = 1 := by sorry
