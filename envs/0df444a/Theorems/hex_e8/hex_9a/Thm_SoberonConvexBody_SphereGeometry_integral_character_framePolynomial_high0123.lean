-- Prove2me | Theorems.hex_e8.hex_9a.Thm_SoberonConvexBody_SphereGeometry_integral_character_framePolynomial_high0123
-- name    : SoberonConvexBody.SphereGeometry.integral_character_framePolynomial_high0123
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:08:32.491692+00:00
-- url     : https://prove2.me/theorems/e89aa3c4-ff87-5d6e-bb54-59609400cb16
-- title:
--   Sphere Geometry: integral character frame Polynomial high0123
-- statement:
--   The exact high-character integral, retaining its concrete sphere moment.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L448-L477
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L448-L477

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

theorem SoberonConvexBody.SphereGeometry.integral_character_framePolynomial_high0123
    (tau : Real) (q : Fin 4 -> V) :
    (∫ u, coordinateCharacter {0,1,2,3} u * framePolynomial tau q u
      ∂ sphereVolume) =
      24 * coordinateMoment {0,1,2,3} * Tensors.B (q 0) (q 1) (q 2) (q 3) := by sorry
