-- Prove2me | Theorems.hex_ec.hex_37.Thm_SoberonConvexBody_SphereGeometry_integrable_absCoordinateProduct
-- name    : SoberonConvexBody.SphereGeometry.integrable_absCoordinateProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:56:58.158625+00:00
-- url     : https://prove2.me/theorems/ec37c33e-1e83-5a79-b0a6-2e2b3cac3361
-- title:
--   Sphere Geometry: integrable abs Coordinate Product
-- statement:
--   The Sphere Geometry construction uses the integrable abs Coordinate Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L167-L177
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L167-L177

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.integrable_absCoordinateProduct (I : Finset (Fin 4)) :
    Integrable (absCoordinateProduct I) sphereVolume := by sorry
