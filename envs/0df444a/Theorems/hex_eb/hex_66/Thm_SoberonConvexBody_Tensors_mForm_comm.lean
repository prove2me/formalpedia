-- Prove2me | Theorems.hex_eb.hex_66.Thm_SoberonConvexBody_Tensors_mForm_comm
-- name    : SoberonConvexBody.Tensors.mForm_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:34:58.114886+00:00
-- url     : https://prove2.me/theorems/eb66ecef-53d1-53c5-acbc-286c656df28a
-- title:
--   Tensors: m Form comm
-- statement:
--   The Tensors construction uses the m Form comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L19-L21
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L19-L21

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

theorem SoberonConvexBody.Tensors.mForm_comm (x y : E4) : mForm x y = mForm y x := by sorry
