-- Prove2me | Theorems.hex_dd.hex_36.Thm_Besicovitch_measurable_measure_ball
-- name    : Besicovitch.measurable_measure_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:06:27.786641+00:00
-- url     : https://prove2.me/theorems/dd3603bc-8ac7-55e1-b9c2-008522d9e3e2
-- title:
--   Besicovitch: measurable measure ball
-- statement:
--   Ball mass is a measurable function of the center for an s-finite measure.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensity.lean#L30-L43
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensity.lean#L30-L43

module
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic
public import Mathlib.MeasureTheory.Measure.Prod
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

theorem Besicovitch.measurable_measure_ball [SecondCountableTopology X] [OpensMeasurableSpace X]
    (mu : Measure X) [SFinite mu] (r : ℝ) :
    Measurable fun x ↦ mu (Metric.ball x r) := by sorry
