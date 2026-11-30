-- Prove2me | Theorems.hex_ef.hex_64.Thm_SoberonConvexBody_EllipsoidScalar_fourth_power_expansion
-- name    : SoberonConvexBody.EllipsoidScalar.fourth_power_expansion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:02:22.441884+00:00
-- url     : https://prove2.me/theorems/ef648968-44bb-46ba-89ef-bf80eb68d124
-- title:
--   Ellipsoid Scalar: fourth power expansion
-- statement:
--   The Ellipsoid Scalar construction uses the fourth power expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidScalar.lean#L131-L164
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidScalar.lean#L131-L164

import Mathlib
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar

theorem SoberonConvexBody.EllipsoidScalar.fourth_power_expansion (a b c d : Real) (hd : 0 ≤ d) (hsmall : d ≤ 1/100)
    (ha : |a-1| ≤ d) (hb : |b| ≤ d) (hc0 : 0 ≤ c) (hc : c ≤ d^2) :
    |positiveRoot a b c ^ 4 - (3-2*a-4*b)| ≤ 200*d^2 := by sorry
