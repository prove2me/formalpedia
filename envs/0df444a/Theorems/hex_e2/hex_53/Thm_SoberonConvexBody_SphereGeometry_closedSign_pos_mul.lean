-- Prove2me | Theorems.hex_e2.hex_53.Thm_SoberonConvexBody_SphereGeometry_closedSign_pos_mul
-- name    : SoberonConvexBody.SphereGeometry.closedSign_pos_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:07:59.942107+00:00
-- url     : https://prove2.me/theorems/e2537e61-cbe9-51e5-a7fd-3e454662ff8e
-- title:
--   Sphere Geometry: closed Sign pos mul
-- statement:
--   The Sphere Geometry construction uses the closed Sign pos mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L45-L55
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L45-L55

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem SoberonConvexBody.SphereGeometry.closedSign_pos_mul (r x : Real) (hr : 0 < r) :
    closedSign (r * x) = closedSign x := by sorry
