-- Prove2me | Theorems.hex_f0.hex_c2.Thm_SoberonConvexBody_SphereGeometry_integrable_coordinateCharacter
-- name    : SoberonConvexBody.SphereGeometry.integrable_coordinateCharacter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:07:59.799991+00:00
-- url     : https://prove2.me/theorems/f0c26cd1-1c84-5994-bfb7-f7a3983f5146
-- title:
--   Sphere Geometry: integrable coordinate Character
-- statement:
--   The Sphere Geometry construction uses the integrable coordinate Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L75-L80
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L75-L80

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

theorem SoberonConvexBody.SphereGeometry.integrable_coordinateCharacter (I : Finset (Fin 4)) :
    Integrable (coordinateCharacter I) sphereVolume := by sorry
