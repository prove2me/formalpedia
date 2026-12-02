-- Prove2me | Theorems.hex_ef.hex_14.Thm_Besicovitch_SixPointConfiguration_two_mul_le_dist_redDisplacement
-- name    : Besicovitch.SixPointConfiguration.two_mul_le_dist_redDisplacement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:21.420092+00:00
-- url     : https://prove2.me/theorems/ef146af6-072e-5bec-bc60-40a238bfafdb
-- title:
--   Six Point Configuration: two mul le dist red Displacement
-- statement:
--   Admissibility gives the endpoint lower bound for the red displacement pair.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L80-L85
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L80-L85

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

theorem Besicovitch.SixPointConfiguration.two_mul_le_dist_redDisplacement {configuration : SixPointConfiguration E} {s : ℝ}
    (h : configuration.IsAdmissibleAt s) :
    2 * s ≤ dist (configuration.redDisplacement .left)
      (configuration.redDisplacement .right) := by sorry
