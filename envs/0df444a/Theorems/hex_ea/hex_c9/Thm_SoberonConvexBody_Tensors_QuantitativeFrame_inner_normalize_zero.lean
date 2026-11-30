-- Prove2me | Theorems.hex_ea.hex_c9.Thm_SoberonConvexBody_Tensors_QuantitativeFrame_inner_normalize_zero
-- name    : SoberonConvexBody.Tensors.QuantitativeFrame.inner_normalize_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:10:30.487373+00:00
-- url     : https://prove2.me/theorems/eac9a221-d3e8-4b07-8b63-d5388cdcf887
-- title:
--   Quantitative Frame: inner normalize zero
-- statement:
--   The Quantitative Frame construction uses the inner normalize zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/QuantitativeFrame.lean#L44-L46
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/QuantitativeFrame.lean#L44-L46

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open scoped BigOperators
open SoberonConvexBody.Tensors.QuantitativeFrame

theorem SoberonConvexBody.Tensors.QuantitativeFrame.inner_normalize_zero (v w : E4) (h : inner Real v w = 0) :
    inner Real (normalize v) w = 0 := by sorry
