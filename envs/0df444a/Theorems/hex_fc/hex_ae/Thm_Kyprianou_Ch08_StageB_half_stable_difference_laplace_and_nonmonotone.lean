-- Prove2me | Theorems.hex_fc.hex_ae.Thm_Kyprianou_Ch08_StageB_half_stable_difference_laplace_and_nonmonotone
-- name    : Kyprianou.Ch08.StageB.half_stable_difference_laplace_and_nonmonotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:48:16.694372+00:00
-- url     : https://prove2.me/theorems/fcaed08c-ffcd-5935-accc-a9b75df5b9ca
-- title:
--   Laplace exponent of unit time minus the half-stable clock
-- statement:
--   For the half-stable subordinator, unit time minus the clock has Laplace exponent ψ(θ)=θ−√(2θ). Its paths are not almost surely antitone.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The difference of unit time and a half-stable subordinator has
Laplace exponent θ minus sqrt(2θ), and does not have nonincreasing paths. -/

theorem Kyprianou.Ch08.StageB.half_stable_difference_laplace_and_nonmonotone {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : ℝ≥0 → Ω → ℝ)
    (hS : IsHalfStableSubordinator P S) (hM : ∀ t, Measurable (S t)) :
    let X (t : ℝ≥0) (w : Ω) := (t : ℝ) - S t w
    (∀ (β : ℝ) (t : ℝ≥0), 0 ≤ β →
      Integrable (fun w => Real.exp (β * X t w)) P ∧
      (∫ w, Real.exp (β * X t w) ∂P) =
        Real.exp ((t : ℝ) * (β - Real.sqrt (2 * β)))) ∧
      ¬ (∀ᵐ w ∂P, Antitone (fun t => X t w)) := by sorry
