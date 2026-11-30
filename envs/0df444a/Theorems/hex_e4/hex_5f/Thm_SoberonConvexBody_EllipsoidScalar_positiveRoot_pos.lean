-- Prove2me | Theorems.hex_e4.hex_5f.Thm_SoberonConvexBody_EllipsoidScalar_positiveRoot_pos
-- name    : SoberonConvexBody.EllipsoidScalar.positiveRoot_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:59.265521+00:00
-- url     : https://prove2.me/theorems/e45f076b-0c8a-4e83-b96a-d06feb5d5b0b
-- title:
--   Ellipsoid Scalar: positive Root pos
-- statement:
--   The Ellipsoid Scalar construction uses the positive Root pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidScalar.lean#L24-L28
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidScalar.lean#L24-L28

import Mathlib
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar

theorem SoberonConvexBody.EllipsoidScalar.positiveRoot_pos (a b c : Real) (ha : 0 < a) (hc : c < 1) :
    0 < positiveRoot a b c := by sorry
