-- Prove2me | Theorems.hex_ef.hex_fe.Thm_SoberonConvexBody_BallLocalization_momentMinimum_pos
-- name    : SoberonConvexBody.BallLocalization.momentMinimum_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:05.402217+00:00
-- url     : https://prove2.me/theorems/effe64c3-2eda-5936-8416-f208da2fe789
-- title:
--   Ball Localization: moment Minimum pos
-- statement:
--   The Ball Localization construction uses the moment Minimum pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocalization.lean#L21-L24
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocalization.lean#L21-L24

import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal BallCompactness

theorem SoberonConvexBody.BallLocalization.momentMinimum_pos : 0 < momentMinimum := by sorry
