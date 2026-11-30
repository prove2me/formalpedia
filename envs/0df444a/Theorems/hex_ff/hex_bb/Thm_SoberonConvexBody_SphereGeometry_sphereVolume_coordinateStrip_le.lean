-- Prove2me | Theorems.hex_ff.hex_bb.Thm_SoberonConvexBody_SphereGeometry_sphereVolume_coordinateStrip_le
-- name    : SoberonConvexBody.SphereGeometry.sphereVolume_coordinateStrip_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:02:57.044356+00:00
-- url     : https://prove2.me/theorems/ffbb8f44-1c13-551b-ab28-fa2fbbaab774
-- title:
--   Sphere Geometry: sphere Volume coordinate Strip le
-- statement:
--   A coarse bound is enough: the cone lies in a box of volume `16*h`,
--   and the cone-to-sphere normalization multiplies by four.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereBounds.lean#L83-L114
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereBounds.lean#L83-L114

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.sphereVolume_coordinateStrip_le (i : Fin 4) (h : Real) (hh : 0 ≤ h) :
    sphereVolume (coordinateStrip i h) ≤ ENNReal.ofReal (64 * h) := by sorry
