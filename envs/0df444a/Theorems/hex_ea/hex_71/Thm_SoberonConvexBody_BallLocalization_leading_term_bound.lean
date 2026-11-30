-- Prove2me | Theorems.hex_ea.hex_71.Thm_SoberonConvexBody_BallLocalization_leading_term_bound
-- name    : SoberonConvexBody.BallLocalization.leading_term_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:31.755124+00:00
-- url     : https://prove2.me/theorems/ea711c82-084e-5d4c-8ed9-04e2f1d0dd94
-- title:
--   Ball Localization: leading term bound
-- statement:
--   Scalar extraction of a leading coefficient without dividing by a variable.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocalization.lean#L30-L43
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocalization.lean#L30-L43

import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal BallCompactness

theorem SoberonConvexBody.BallLocalization.leading_term_bound (w a y b r m : Real)
    (hm : 0 ≤ m) (ha : m/2 ≤ a)
    (hw : |w| ≤ b) (he : |w-a*y| ≤ r) :
    m*|y| ≤ 2*b+2*r := by sorry
