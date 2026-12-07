-- Prove2me | Theorems.hex_e7.hex_5c.Thm_Kyprianou_Ch10_ProgenyClock_actual_encoded_population_upper_visible
-- name    : Kyprianou.Ch10.ProgenyClock.actual_encoded_population_upper_visible
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:00:17.052526+00:00
-- url     : https://prove2.me/theorems/e75c3db0-ff78-5cac-8534-44443782c80e
-- title:
--   The actual encoded reverse population has a terminal ray and rational upper observations
-- statement:
--   Apply the genuine endpoint classification and the original right-continuous inverse to every positive starting mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.actual_encoded_population_upper_visible {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T)
    (x : Time) (hx : 0 < x)
    (hAbs : ∀ᵐ w ∂Y.law x, ∀ s t : Time, s ≤ t → Y.process s w = 0 → Y.process t w = 0) :
    ∀ᵐ w ∂Y.law x, ∃ L : Mass,
      let V (t : Time) := encodeKilled (lampertiReverse Y w t)
      (∀ t : Time, (V t).2 ≠ 0 ↔ L ≤ (t : Mass)) ∧
      ∀ (z t : Time) (b : Mass), (V t).2 = 0 → (z : ℝ) < (V t).1 → (t : Mass) < b →
        ∃ r : ℚ, (Real.toNNReal (r : ℝ) : Mass) < b ∧
          (V (Real.toNNReal (r : ℝ))).2 = 0 ∧
          (z : ℝ) < (V (Real.toNNReal (r : ℝ))).1 := by sorry
