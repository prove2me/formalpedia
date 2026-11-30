-- Prove2me | Theorems.hex_ea.hex_d6.Thm_SoberonConvexBody_BallReflection_volume_hyperplane_zero
-- name    : SoberonConvexBody.BallReflection.volume_hyperplane_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:26.246922+00:00
-- url     : https://prove2.me/theorems/ead6dceb-cf08-5f7c-99a3-0c3193518076
-- title:
--   Ball Reflection: volume hyperplane zero
-- statement:
--   The Ball Reflection construction uses the volume hyperplane zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L36-L65
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L36-L65

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.volume_hyperplane_zero (a : E4) (ha : a ≠ 0) (t : Real) :
    (volume : Measure E4) {x | inner Real x a=t} = 0 := by sorry
