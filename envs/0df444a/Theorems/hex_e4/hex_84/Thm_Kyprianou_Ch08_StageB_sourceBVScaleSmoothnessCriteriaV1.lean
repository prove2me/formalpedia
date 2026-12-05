-- Prove2me | Theorems.hex_e4.hex_84.Thm_Kyprianou_Ch08_StageB_sourceBVScaleSmoothnessCriteriaV1
-- name    : Kyprianou.Ch08.StageB.sourceBVScaleSmoothnessCriteriaV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:12:27.61971+00:00
-- url     : https://prove2.me/theorems/e48462d5-f249-53b6-9ca9-824c2f7841e1
-- title:
--   Uniform-discount bounded-variation scale smoothness criteria
-- statement:
--   For each nonnegative discount the C¹ scale criterion is atomlessness, and the finite higher-order criterion is smoothness of the negative jump tail.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_21.hex_90.Thm_Kyprianou_Ch08_StageB_sourceBVDampedScale_smoothness_iff_jumpTailV1
import Theorems.hex_18.hex_a4.Thm_Kyprianou_Ch08_StageB_negativeTailContinuousIffAtomlessV1
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set intervalIntegral ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ContDiff
set_option autoImplicit false

open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem Kyprianou.Ch08.StageB.sourceBVScaleSmoothnessCriteriaV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ W : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (q : ℝ) (hq : 0 ≤ q) (hW : IsQScale ψ q W) :
    (ContDiffOn ℝ 1 W (Ioi (0 : ℝ)) ↔ HasAtomlessNegativeLevyMeasure D.triplet.levyMeasure) ∧
    ∀ n : ℕ, 2 ≤ n → (ContDiffOn ℝ n W (Ioi (0 : ℝ)) ↔
      HasSmoothJumpTail D.triplet.levyMeasure (n - 1)) := by sorry
