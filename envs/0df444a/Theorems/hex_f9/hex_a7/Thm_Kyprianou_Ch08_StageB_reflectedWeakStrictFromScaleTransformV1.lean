-- Prove2me | Theorems.hex_f9.hex_a7.Thm_Kyprianou_Ch08_StageB_reflectedWeakStrictFromScaleTransformV1
-- name    : Kyprianou.Ch08.StageB.reflectedWeakStrictFromScaleTransformV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:35:40.173869+00:00
-- url     : https://prove2.me/theorems/f9a711a5-a6e3-53d1-98e3-e7d52889dcb1
-- title:
--   Weak and strict reflected crossing agree from the scale transform
-- statement:
--   A continuous reflected exit transform implies almost sure equality of weak and strict infimum-reflected crossings for an interior initial reserve.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_e3.hex_1b.Thm_Kyprianou_Ch08_StageB_monotoneDiscountLimitSqueezesClockPayoffV1
import Theorems.hex_76.hex_bc.Thm_Kyprianou_Ch08_StageB_positiveScalePrimitiveContinuousV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.reflectedWeakStrictFromScaleTransformV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ W : ℝ → ℝ) (hW : IsQScale ψ 1 W)
    (x c : ℝ) (hx : 0 < x) (hxc : x < c)
    (hmeas : ∀ b : ℝ, AEMeasurable (reflectedInfExit D.X (c-x) b) P)
    (htr : ∀ b : ℝ, c-x ≤ b → (Zscale 1 W b ≠ 0) ∧
      (∫ w, discountedAt 1 (reflectedInfExit D.X (c-x) b w) ∂P) =
          Zscale 1 W (c-x) / Zscale 1 W b) :
    ∀ᵐ w ∂P, tauWeakAbove (reflectAtInf D.X (c-x)) c w =
      reflectedInfExit D.X (c-x) c w := by sorry
