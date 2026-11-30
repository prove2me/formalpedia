-- Prove2me | Theorems.hex_ed.hex_23.Thm_SoberonConvexBody_Tensors_IsONFrame_ext_inner
-- name    : SoberonConvexBody.Tensors.IsONFrame.ext_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:34:42.986625+00:00
-- url     : https://prove2.me/theorems/ed230f85-eaff-59e9-a6d0-c633b0f49b26
-- title:
--   Is ONFrame: ext inner
-- statement:
--   The Is ONFrame construction uses the ext inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L41-L45
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L41-L45

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Tensors.IsONFrame.ext_inner {q : Fin 4 -> E4} (hq : IsONFrame q)
    {x y : E4} (h : forall i, inner Real (q i) x = inner Real (q i) y) : x = y := by sorry
