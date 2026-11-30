-- Prove2me | Theorems.hex_e0.hex_df.Thm_SoberonConvexBody_volumeIoiPow_three_radialSlice
-- name    : SoberonConvexBody.volumeIoiPow_three_radialSlice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:44:18.961391+00:00
-- url     : https://prove2.me/theorems/e0df6001-6b8b-44a3-af60-05b6fcdda8f9
-- title:
--   Soberon Convex Body: volume Ioi Pow three radial Slice
-- statement:
--   In dimension four, the radial Haar factor assigns mass `a / 4` to the
--   positive radii whose fourth power is at most `a`.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L402-L462
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L402-L462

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

theorem SoberonConvexBody.volumeIoiPow_three_radialSlice
    (a : ℝ) (ha : 0 ≤ a) :
    Measure.volumeIoiPow 3
        {r : Set.Ioi (0 : ℝ) | (r : ℝ) ^ 4 ≤ a} =
      ENNReal.ofReal (a / 4) := by sorry
