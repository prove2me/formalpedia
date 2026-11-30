-- Prove2me | Theorems.hex_f2.hex_69.Thm_SoberonConvexBody_SphereGeometry_coordinateCharacter_signChange
-- name    : SoberonConvexBody.SphereGeometry.coordinateCharacter_signChange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:07:39.301554+00:00
-- url     : https://prove2.me/theorems/f2698654-7f2b-482d-9561-de248bea7b7a
-- title:
--   Sphere Geometry: coordinate Character sign Change
-- statement:
--   The Sphere Geometry construction uses the coordinate Character sign Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L165-L173
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L165-L173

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

theorem SoberonConvexBody.SphereGeometry.coordinateCharacter_signChange
    (I : Finset (Fin 4)) (s : SignQuad) (u : UnitSphere)
    (hu : forall i : Fin 4, (u : V) i ≠ 0) :
    coordinateCharacter I (sphereMap (signChange s) u) =
      cubeCharacter I s * coordinateCharacter I u := by sorry
