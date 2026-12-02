-- Prove2me | Theorems.hex_fc.hex_3d.Thm_Besicovitch_lowerOneDensity_eventually_ball_measure_gt
-- name    : Besicovitch.lowerOneDensity_eventually_ball_measure_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:06:23.106609+00:00
-- url     : https://prove2.me/theorems/fc3d9f4a-6087-5d40-902b-058aa069177f
-- title:
--   Besicovitch: lower One Density eventually ball measure gt
-- statement:
--   A strict lower-density bound holds as a mass bound on every sufficiently small ball.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/DensityBasic.lean#L35-L59
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/DensityBasic.lean#L35-L59

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem Besicovitch.lowerOneDensity_eventually_ball_measure_gt {s : Set X} {x : X} {β : ℝ}
    (hβ : 0 ≤ β) (h : ENNReal.ofReal β < lowerOneDensity s x) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ r : ℝ, 0 < r → r < scale →
      ENNReal.ofReal (2 * β * r) < μH[1] (s ∩ Metric.ball x r) := by sorry
