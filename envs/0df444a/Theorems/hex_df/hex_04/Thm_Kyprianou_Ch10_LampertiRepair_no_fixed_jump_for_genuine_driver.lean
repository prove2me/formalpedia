-- Prove2me | Theorems.hex_df.hex_04.Thm_Kyprianou_Ch10_LampertiRepair_no_fixed_jump_for_genuine_driver
-- name    : Kyprianou.Ch10.LampertiRepair.no_fixed_jump_for_genuine_driver
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:47:41.433258+00:00
-- url     : https://prove2.me/theorems/df040ea6-23b7-5210-932a-bcf45d23b0f2
-- title:
--   A genuine driver does not jump at deterministic times
-- statement:
--   Stationary increments and continuity in probability give equality with its left limit at each fixed time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.no_fixed_jump_for_genuine_driver {D : Type} [MeasurableSpace D] (X : Levy.PositiveJumpPaths D)
    (hX : Levy.HasLevyLaw X) (x : ℝ) (a : Time) (ha : 0 < a) :
    ∀ᵐ w ∂X.law x, Tendsto (fun t => X.path t w) (𝓝[<] a) (𝓝 (X.path a w)) := by
  sorry
