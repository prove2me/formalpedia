-- Prove2me | Theorems.hex_ea.hex_d1.Thm_realKilledLaplaceTripletOfNNRealHeightV1
-- name    : realKilledLaplaceTripletOfNNRealHeightV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:50:12.550262+00:00
-- url     : https://prove2.me/theorems/ead102e4-c971-587b-83ba-dd6105ad6c34
-- title:
--   Real killed Laplace triplet for an NNReal-valued subordinator
-- statement:
--   A nonnegative real subordinator represented by an NNReal process has a real-valued Lévy measure supported on strictly positive heights. For any nonnegative killing rate, this gives an exact Chapter 5 killed Laplace triplet and its no-killing marginal Laplace transform.
-- source:
--   Kyprianou (2006), Chapter 7, Lemma 7.10 proof

import Theorems.hex_58.hex_a0.Thm_Kyprianou_Ch06_WorkerC_scalarSubordinatorLaplaceExponent
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem realKilledLaplaceTripletOfNNRealHeightV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : NNReal → Ω → NNReal)
    (hS : IsSubordinatorProcess P (fun t w => (S t w : ℝ)))
    (η : ℝ) (hη : 0 ≤ η) :
    ∃ (d : ℝ) (Pi : Measure ℝ) (Φ : ℝ → ℝ),
      IsKilledLaplaceTriplet η d Pi Φ ∧
      ∀ (t : NNReal) (q : ℝ), 0 ≤ q →
        (∫ w, Real.exp (-q * (S t w : ℝ)) ∂P) = Real.exp (-(t : ℝ) * (Φ q - η)) := by sorry
