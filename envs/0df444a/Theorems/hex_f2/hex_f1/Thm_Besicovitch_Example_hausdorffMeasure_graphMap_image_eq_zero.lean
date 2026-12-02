-- Prove2me | Theorems.hex_f2.hex_f1.Thm_Besicovitch_Example_hausdorffMeasure_graphMap_image_eq_zero
-- name    : Besicovitch.Example.hausdorffMeasure_graphMap_image_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:00:54.317385+00:00
-- url     : https://prove2.me/theorems/f2f1e56c-b4eb-5491-a234-98e333f0cd68
-- title:
--   Example: hausdorff Measure graph Map image eq zero
-- statement:
--   The graph over a Lebesgue-null set is `μH[1]`-null.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L142-L146
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L142-L146

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.hausdorffMeasure_graphMap_image_eq_zero {A : Set ℝ} (hA : volume A = 0) :
    μH[1] (graphMap '' A) = 0 := by sorry
