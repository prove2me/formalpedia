-- Prove2me | Theorems.hex_e9.hex_3d.Thm_SoberonConvexBody_SphereGeometry_measurable_coordinateCharacter
-- name    : SoberonConvexBody.SphereGeometry.measurable_coordinateCharacter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:06:18.596162+00:00
-- url     : https://prove2.me/theorems/e93d0577-feee-59f9-a424-f824783b366c
-- title:
--   Sphere Geometry: measurable coordinate Character
-- statement:
--   The Sphere Geometry construction uses the measurable coordinate Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L65-L73
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L65-L73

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

theorem SoberonConvexBody.SphereGeometry.measurable_coordinateCharacter (I : Finset (Fin 4)) :
    Measurable (coordinateCharacter I) := by sorry
