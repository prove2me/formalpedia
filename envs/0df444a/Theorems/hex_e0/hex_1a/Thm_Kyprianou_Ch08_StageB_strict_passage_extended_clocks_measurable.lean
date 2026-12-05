-- Prove2me | Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
-- name    : Kyprianou.Ch08.StageB.strict_passage_extended_clocks_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:57:12.59916+00:00
-- url     : https://prove2.me/theorems/e01a457b-c971-5989-89ef-5f7be18f6af6
-- title:
--   Strict upper and lower first-passage clocks are measurable on the extended half-line
-- statement:
--   For a path family with measurable coordinates and right-continuous sample paths, each strict first-passage clock is measurable as an extended nonnegative random variable. This includes the event that the time is infinite.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_0f.hex_5d.Def_Kyprianou_Ch08_MeasurablePaths
import Theorems.hex_a4.hex_b6.Thm_Kyprianou_Ch08_StageB_p2m87ex_first_passage_strict_measurable
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Filter Topology MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.strict_passage_extended_clocks_measurable {Ω : Type} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (k : ℝ) (hm : ∀ t, Measurable (X t))
    (hr : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) :
    @Measurable Ω ℝ≥0∞ _ _ (fun ω => (tauPlus X k ω : ℝ≥0∞)) ∧
      @Measurable Ω ℝ≥0∞ _ _ (fun ω => (tauMinus X k ω : ℝ≥0∞)) := by sorry
