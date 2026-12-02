-- Prove2me | Theorems.hex_ed.hex_05.Thm_Besicovitch_ediam_le_hausdorffMeasure_one_of_isPreconnected
-- name    : Besicovitch.ediam_le_hausdorffMeasure_one_of_isPreconnected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:02.647617+00:00
-- url     : https://prove2.me/theorems/ed050323-7dda-5bd6-9af9-271d28acdbc5
-- title:
--   Besicovitch: ediam le hausdorff Measure one of is Preconnected
-- statement:
--   The Hausdorff one-measure of a preconnected set bounds its extended diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Continuum.lean#L43-L46
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Continuum.lean#L43-L46

module
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Order.IntermediateValue
public import Definitions.hex_2c.hex_c5.Def_Besicovitch_Rectifiability_Continuum
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped MeasureTheory
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem Besicovitch.ediam_le_hausdorffMeasure_one_of_isPreconnected {s : Set X} (hs : IsPreconnected s) :
    Metric.ediam s ≤ μH[1] s := by sorry
