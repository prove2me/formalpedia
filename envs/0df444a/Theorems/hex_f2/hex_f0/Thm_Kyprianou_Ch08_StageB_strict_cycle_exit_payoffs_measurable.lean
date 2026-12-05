-- Prove2me | Theorems.hex_f2.hex_f0.Thm_Kyprianou_Ch08_StageB_strict_cycle_exit_payoffs_measurable
-- name    : Kyprianou.Ch08.StageB.strict_cycle_exit_payoffs_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:14:30.723866+00:00
-- url     : https://prove2.me/theorems/f2f00473-c7f9-5da4-96ef-5ac049bf93c2
-- title:
--   Measurable stopping rewards for a two-sided impulse cycle
-- statement:
--   For an all-path right-continuous process with measurable sections, the discount at an upper-before-lower exit and the tilted terminal reward at a lower-before-upper exit are measurable.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.strict_cycle_exit_payoffs_measurable {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (q θ r b : ℝ) (hm : ∀ t, Measurable (X t))
    (hr : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) :
    Measurable (strictUpperCycleDiscount X q r b) ∧
      Measurable (strictDownTiltedCyclePayoff X q θ r b) := by sorry
