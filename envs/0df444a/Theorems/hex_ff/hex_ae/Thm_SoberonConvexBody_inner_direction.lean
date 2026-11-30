-- Prove2me | Theorems.hex_ff.hex_ae.Thm_SoberonConvexBody_inner_direction
-- name    : SoberonConvexBody.inner_direction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:39.11523+00:00
-- url     : https://prove2.me/theorems/ffae5f96-1550-5ab4-bd0d-0cfc4c81adc0
-- title:
--   Soberon Convex Body: inner direction
-- statement:
--   The radial direction pairs with the vector to its norm.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L173-L177
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L173-L177

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.inner_direction {x : E4} (hx : x ≠ 0) :
    inner ℝ x (direction x) = ‖x‖ := by sorry
