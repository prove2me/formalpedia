-- Prove2me | Theorems.hex_ff.hex_dc.Thm_intrinsicCountRestrictedLawOfRawRestrictedLawV1
-- name    : intrinsicCountRestrictedLawOfRawRestrictedLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:01:04.697989+00:00
-- url     : https://prove2.me/theorems/ffdc2d86-d669-55bf-8d5c-6cd96e4d6de2
-- title:
--   Intrinsic count law respects weighted raw path law
-- statement:
--   Transfer the exact intrinsic count using its pathwise support or the trace sigma-algebra on valid paths.

import Theorems.hex_39.hex_62.Thm_intrinsicJumpCountProfilesTransferOfEqualRawPathLawV1
import Theorems.hex_da.hex_2f.Thm_intrinsicJumpCountAEMeasurableAllPathsV1
import Mathlib.Probability.Independence.Integration
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem intrinsicCountRestrictedLawOfRawRestrictedLawV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (U : Ω → NNReal → ℝ) (hU : Measurable U)
    (valid : (NNReal → ℝ) → Prop) (v₀ : Subtype valid)
    (hRight : ∀ f, valid f → ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ f, valid f → ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)))
    (hZero : ∀ f, valid f → Function.leftLim f 0 = f 0)
    (hV : ∀ᵐ w ∂P, valid (U w))
    (A : Set Ω) (hA : MeasurableSet A)
    (hFuture : (P.restrict A).map U = P A • P.map U)
    (C : Set (ℝ × ℝ)) (hC : MeasurableSet C) :
    let K (w : Ω) := Kyprianou.Ch04.pathJumpMeasure
      (fun t v => U v t) (fun t v => Function.leftLim (U v) t) w C
    (P.restrict A).map K = P A • P.map K  := by sorry
