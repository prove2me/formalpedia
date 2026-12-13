-- Prove2me | Theorems.hex_ff.hex_36.Thm_RefractedLevy2010_Bridges_occupationTimeFirst
-- name    : RefractedLevy2010.Bridges.occupationTimeFirst
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:27:32.62926+00:00
-- url     : https://prove2.me/theorems/ff362455-ce32-5ac0-b4ec-8a81189e69dd
-- title:
--   Time-first form of stopped discounted occupation
-- statement:
--   Apply Tonelli and transport positive real time to the nonnegative clock. The result applies to the exact measurable stopping clock and all Borel rewards.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory Set Filter RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.occupationTimeFirst {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Measurable (Function.uncurry U))
    (q : ℝ) (T : Ω → ℝ≥0∞) (hT : Measurable T) (B : Set ℝ) (hB : MeasurableSet B) :
    occupation P U q T B =
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q*(t : ℝ))) *
        P {ω | (t : ℝ≥0∞) < T ω ∧ U t ω ∈ B} ∂positiveTimeLebesgue  := by sorry
