-- Prove2me | Theorems.hex_e0.hex_1f.Thm_SoberonConvexBody_SphereGeometry_linear_selection
-- name    : SoberonConvexBody.SphereGeometry.linear_selection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:09:02.376272+00:00
-- url     : https://prove2.me/theorems/e01f7ce7-52bc-5083-9c0c-3ae712adfaef
-- title:
--   Sphere Geometry: linear selection
-- statement:
--   The Sphere Geometry construction uses the linear selection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L39-L44
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L39-L44

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.SphereGeometry.linear_selection (I : Finset (Fin 4)) (k : Fin 4) :
    (∑ s : SignQuad, cubeCharacter I s * signFactor (quadPattern s k)) =
      if I = {k} then (16 : Real) else 0 := by sorry
