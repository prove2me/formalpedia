-- Prove2me | Theorems.hex_e8.hex_59.Thm_SoberonConvexBody_SphereGeometry_integral_character_coordinate
-- name    : SoberonConvexBody.SphereGeometry.integral_character_coordinate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:09:06.68558+00:00
-- url     : https://prove2.me/theorems/e859e4f4-c704-595b-b38f-521618a256be
-- title:
--   Sphere Geometry: integral character coordinate
-- statement:
--   The Sphere Geometry construction uses the integral character coordinate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L54-L83
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L54-L83

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.SphereGeometry.integral_character_coordinate (I : Finset (Fin 4)) (k : Fin 4) :
    (∫ u : UnitSphere, coordinateCharacter I u * (u : V) k ∂sphereVolume) =
      if I = {k} then coordinateMoment {k} else 0 := by sorry
