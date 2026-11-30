-- Prove2me | Theorems.hex_fa.hex_3e.Thm_SoberonConvexBody_SphereGeometry_absCoordinateProduct_le_one
-- name    : SoberonConvexBody.SphereGeometry.absCoordinateProduct_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:56:44.071972+00:00
-- url     : https://prove2.me/theorems/fa3eea21-f3e5-52cc-9caf-ff5ec66d6d87
-- title:
--   Sphere Geometry: abs Coordinate Product le one
-- statement:
--   The Sphere Geometry construction uses the abs Coordinate Product le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L158-L165
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L158-L165

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.absCoordinateProduct_le_one (I : Finset (Fin 4)) (u : UnitSphere) :
    absCoordinateProduct I u <= 1 := by sorry
