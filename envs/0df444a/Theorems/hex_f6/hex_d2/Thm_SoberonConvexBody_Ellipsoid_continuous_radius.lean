-- Prove2me | Theorems.hex_f6.hex_d2.Thm_SoberonConvexBody_Ellipsoid_continuous_radius
-- name    : SoberonConvexBody.Ellipsoid.continuous_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:58.858754+00:00
-- url     : https://prove2.me/theorems/f6d2cbe1-1407-5029-a285-b751685c27e0
-- title:
--   Ellipsoid: continuous radius
-- statement:
--   The Ellipsoid construction uses the continuous radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L61-L64
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L61-L64

import Mathlib
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity

theorem SoberonConvexBody.Ellipsoid.continuous_radius (e : E4 ≃ₗ[Real] E4) (t : E4) : Continuous (radius e t) := by sorry
