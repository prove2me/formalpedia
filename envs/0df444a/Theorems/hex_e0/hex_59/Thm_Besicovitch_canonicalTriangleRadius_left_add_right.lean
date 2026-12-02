-- Prove2me | Theorems.hex_e0.hex_59.Thm_Besicovitch_canonicalTriangleRadius_left_add_right
-- name    : Besicovitch.canonicalTriangleRadius_left_add_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:52.344913+00:00
-- url     : https://prove2.me/theorems/e05935a8-a1db-516f-a171-1d3ada3ac445
-- title:
--   Besicovitch: canonical Triangle Radius left add right
-- statement:
--   The left and right canonical radii sum to their center distance.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/CanonicalTriangle.lean#L45-L49
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/CanonicalTriangle.lean#L45-L49

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]

theorem Besicovitch.canonicalTriangleRadius_left_add_right (root left right : X) :
    canonicalTriangleRadius root left right .left +
      canonicalTriangleRadius root left right .right = dist left right := by sorry
