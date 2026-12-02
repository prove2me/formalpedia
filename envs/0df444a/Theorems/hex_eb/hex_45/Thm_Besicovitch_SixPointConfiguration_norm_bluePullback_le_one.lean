-- Prove2me | Theorems.hex_eb.hex_45.Thm_Besicovitch_SixPointConfiguration_norm_bluePullback_le_one
-- name    : Besicovitch.SixPointConfiguration.norm_bluePullback_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:06.425162+00:00
-- url     : https://prove2.me/theorems/eb454bac-971c-515e-8e82-f51e27bad464
-- title:
--   Six Point Configuration: norm blue Pullback le one
-- statement:
--   Pulled-back blue child displacements have norm at most one.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L55-L58
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L55-L58

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
open Besicovitch.SixPointConfiguration

theorem Besicovitch.SixPointConfiguration.norm_bluePullback_le_one {configuration : SixPointConfiguration E} {s : ℝ}
    (h : configuration.IsAdmissibleAt s) {label : SixPointLabel} (hlabel : label ≠ .root) :
    ‖configuration.bluePullback label‖ ≤ 1 := by sorry
