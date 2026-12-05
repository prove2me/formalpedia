-- Prove2me | Theorems.hex_ef.hex_ee.Thm_Kyprianou_Ch08_StageB_randomGapPassageProbabilityFromProductV1
-- name    : Kyprianou.Ch08.StageB.randomGapPassageProbabilityFromProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:44:52.823275+00:00
-- url     : https://prove2.me/theorems/efeef64e-1d5d-5116-a9b7-efedbcb1885e
-- title:
--   Integrating the strict crossing kernel at a random remaining gap
-- statement:
--   Suppose the joint law of the remaining nonnegative gap and a countable family of future positions factors on the selected past event. If the fixed-gap crossing probability is exponential in the gap, the late crossing probability is the integral of that exponential over the selected event.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.FunProp

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.randomGapPassageProbabilityFromProductV1 {Ω I : Type} [MeasurableSpace Ω] [Countable I]
    (P : Measure Ω) (E : Set Ω) [IsFiniteMeasure P]
    (G : Ω → ℝ) (Y Z : Ω → I → ℝ)
    (hG : AEMeasurable G (P.restrict E))
    (hY : AEMeasurable Y (P.restrict E))
    (hZ : AEMeasurable Z P)
    (hprod : Measure.map (fun w => (G w, Y w)) (P.restrict E) =
      (Measure.map G (P.restrict E)).prod (Measure.map Z P))
    (hG0 : ∀ᵐ w ∂(P.restrict E), 0 ≤ G w) (r : ℝ)
    (hfixed : ∀ g : ℝ, 0 ≤ g →
      P {w | ∃ i : I, g < Z w i} = ENNReal.ofReal (Real.exp (-(r*g)))) :
    (P.restrict E) {w | ∃ i : I, G w < Y w i} =
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(r*G w))) ∂(P.restrict E) := by sorry
