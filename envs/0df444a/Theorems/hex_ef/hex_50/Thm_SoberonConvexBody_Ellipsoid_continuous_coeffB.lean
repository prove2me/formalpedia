-- Prove2me | Theorems.hex_ef.hex_50.Thm_SoberonConvexBody_Ellipsoid_continuous_coeffB
-- name    : SoberonConvexBody.Ellipsoid.continuous_coeffB
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:11:48.570601+00:00
-- url     : https://prove2.me/theorems/ef505aef-502c-5363-bb61-016811dff3b1
-- title:
--   Ellipsoid: continuous coeff B
-- statement:
--   The Ellipsoid construction uses the continuous coeff B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L58-L59
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L58-L59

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

theorem SoberonConvexBody.Ellipsoid.continuous_coeffB (e : E4 ≃ₗ[Real] E4) (t : E4) : Continuous (coeffB e t) := by sorry
