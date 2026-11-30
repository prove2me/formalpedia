-- Prove2me | Theorems.hex_f3.hex_1f.Thm_SoberonConvexBody_Tensors_obstruction_reframe_eq_zero
-- name    : SoberonConvexBody.Tensors.obstruction_reframe_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:35:58.385368+00:00
-- url     : https://prove2.me/theorems/f31f9bb1-ccea-541c-afeb-4c6c93c18f91
-- title:
--   Tensors: obstruction reframe eq zero
-- statement:
--   The Tensors construction uses the obstruction reframe eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L155-L173
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L155-L173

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

theorem SoberonConvexBody.Tensors.obstruction_reframe_eq_zero (tau : Real) (q : Fin 4 -> E4)
    (hz : obstruction tau q = 0) (p : Equiv.Perm (Fin 4)) (s : Fin 4 -> Real) :
    obstruction tau (reframe p s q) = 0 := by sorry
