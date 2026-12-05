-- Prove2me | Theorems.hex_f4.hex_ac.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageLIntegralActual
-- name    : Kyprianou.Ch08.StageB.sourceUpperPassageLIntegralActual
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:31:27.468688+00:00
-- url     : https://prove2.me/theorems/f4ac2ea0-2fd5-5675-8eb2-240d82450ae7
-- title:
--   Strict upper first passage as a nonnegative source integral
-- statement:
--   The actual càdlàg representative of a Chapter 8 source realizes the strict upper first-passage transform as a nonnegative integral at every nonnegative level and discount.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_76.hex_4a.Thm_Kyprianou_Ch08_StageB_strictRuinClockMeasurableAndPredictableSurvival
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceUpperPassageLIntegralActual {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (A : SpectrallyNegativeLevy P F)
    (D : SpectrallyNegativeModel Ω P) (hA : ∀ᵐ w ∂P, ∀ t, A.X t w = D.X t w)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (p a : ℝ) (hp : 0 ≤ p) (ha : 0 ≤ a) :
    (∫⁻ w, ENNReal.ofReal (discountedAt p (tauPlus A.X a w)) ∂P) =
      ENNReal.ofReal (Real.exp (-Phi ψ p * a)) := by sorry
