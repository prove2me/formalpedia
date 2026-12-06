-- Prove2me | Theorems.hex_fa.hex_7d.Thm_Kyprianou_Ch09_Games_sourceZeroSurvivalMomentV1
-- name    : Kyprianou.Ch09.Games.sourceZeroSurvivalMomentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T23:21:29.876384+00:00
-- url     : https://prove2.me/theorems/fa7dd008-74d7-5f48-8f9f-51cabaa62511
-- title:
--   Zero-scale survival gives the perpetual McKean coefficient
-- statement:
--   The same Chapter 8 model has the weak CDF of its all-time depth given by the survival scale; integrating this CDF identifies the zero-discount coefficient.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod



open MeasureTheory Filter Set Topology Kyprianou.Ch09.B1 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal
set_option autoImplicit false

/-- Fubini for the exponential of a nonnegative random variable. The
CDF uses the weak inequality, so an atom at zero is retained. -/

theorem Kyprianou.Ch09.Games.sourceZeroSurvivalMomentV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (W : ℝ → ℝ)
    (hExp : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hV : HasSourceScaleFamily ψ V) (hDrift : DriftsToPositiveInfinity P D.X)
    (hW : IsScale ψ 0 W) (hEq : W = V 0) (hψ : 0 < ψ 1)
    (m : ℝ) (hm : HasPositiveFiniteRightPsiSlope ψ m)
    (hI : AEMeasurable (pathInfAt D.X ⊤) P)
    (h0 : ∀ᵐ w ∂P, D.X 0 w = 0)
    (hB : ∀ᵐ w ∂P, BddBelow (range (fun t => D.X t w))) :
    (∫ w, Real.exp (pathInfAt D.X ⊤ w) ∂P) = m / ψ 1 ∧
      (∀ t : ℝ, 0 ≤ t → P.real {w | -pathInfAt D.X ⊤ w ≤ t} = m * W t) := by sorry
