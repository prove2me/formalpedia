-- Prove2me | Theorems.hex_f6.hex_53.Thm_Besicovitch_mem_colorBallUnion
-- name    : Besicovitch.mem_colorBallUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:51:24.025004+00:00
-- url     : https://prove2.me/theorems/f653ea49-fc49-572a-be96-d11fe5edcd97
-- title:
--   Besicovitch: mem color Ball Union
-- statement:
--   Membership in a color ball union is witnessed by a supported index of that color.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/PackingMeasure.lean#L37-L47
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/PackingMeasure.lean#L37-L47

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_0a.hex_a7.Def_Besicovitch_BPC_PackingMeasure
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open Besicovitch
variable {X : Type*} [MetricSpace X]

theorem Besicovitch.mem_colorBallUnion {support : Finset SixPointIndex}
    {center : support → X}
    {radius : support → ℝ} {color : SixPointColor} {x : X} :
    x ∈ colorBallUnion support center radius color ↔
      ∃ i : support, i.1.1 = color ∧ x ∈ Metric.ball (center i) (radius i) := by sorry
