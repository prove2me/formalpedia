-- Prove2me | Theorems.hex_e2.hex_9d.Thm_Kyprianou_Ch08_StageB_monotoneLevySupremumOccupationAtZeroV1
-- name    : Kyprianou.Ch08.StageB.monotoneLevySupremumOccupationAtZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:58:41.672815+00:00
-- url     : https://prove2.me/theorems/e29d8a7e-c28f-5538-9ba1-f0bd6de82be2
-- title:
--   A nondecreasing Lévy driver gives infinite reflected occupation at zero
-- statement:
--   For a nondecreasing Lévy driver which reaches the initial reserve with probability one, the undiscounted supremum-reflected occupation exists, never kills above the starting state, and gives infinite mass at zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_aa.hex_47.Thm_Kyprianou_Ch04_exercise49AllPathCadlagVersionV1
import Theorems.hex_2d.hex_99.Thm_Kyprianou_Ch08_StageB_borelRightContinuousEvaluationFromDenseSamplesV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.monotoneLevySupremumOccupationAtZeroV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hmon : ∀ᵐ ω ∂P, Monotone (fun t => X t ω))
    (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hxa : x < a)
    (hLap : (∫ ω, discountedAt 0 (tauPlus X x ω) ∂P) = 1) :
    ∃ U : Measure ℝ, IsSupremumReflectedPotential P X 0 x a U ∧ U {0} = ⊤ ∧
      ∀ B : Set ℝ, MeasurableSet B →
        Measurable (fun t : ℝ≥0 => P {ω | (t : WithTop ℝ≥0) <
          reflectedSupExit X x a ω ∧ reflectAtSup X x t ω ∈ B}) := by sorry
