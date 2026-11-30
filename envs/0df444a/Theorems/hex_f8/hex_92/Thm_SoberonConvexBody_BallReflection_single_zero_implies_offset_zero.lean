-- Prove2me | Theorems.hex_f8.hex_92.Thm_SoberonConvexBody_BallReflection_single_zero_implies_offset_zero
-- name    : SoberonConvexBody.BallReflection.single_zero_implies_offset_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:29.890236+00:00
-- url     : https://prove2.me/theorems/f892011d-dcd9-537e-855d-e1c2eb8c6350
-- title:
--   Ball Reflection: single zero implies offset zero
-- statement:
--   The Ball Reflection construction uses the single zero implies offset zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L236-L246
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L236-L246

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.single_zero_implies_offset_zero (a : E4) (ha : norm a=1) (t : Real)
    (hz : (∫ x, single a t x ∂ballMeasure)=0) : t=0 := by sorry
