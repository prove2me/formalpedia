-- Prove2me | Theorems.hex_ec.hex_a0.Thm_Besicovitch_Example_hausdorffMeasure_graphMap_image_Ico_le
-- name    : Besicovitch.Example.hausdorffMeasure_graphMap_image_Ico_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:18.498143+00:00
-- url     : https://prove2.me/theorems/eca0504a-1e33-5f0b-b0f3-3840e837908f
-- title:
--   Example: hausdorff Measure graph Map image Ico le
-- statement:
--   **(B≤ on intervals)** The graph over `[a, b)` has Hausdorff measure at most `2 (b - a)`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Cover.lean#L70-L114
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Cover.lean#L70-L114

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.hausdorffMeasure_graphMap_image_Ico_le {a b : ℝ} (hab : a ≤ b) :
    μH[1] (graphMap '' Ico a b) ≤ ENNReal.ofReal (2 * (b - a)) := by sorry
