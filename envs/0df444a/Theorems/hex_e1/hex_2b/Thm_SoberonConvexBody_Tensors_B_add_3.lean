-- Prove2me | Theorems.hex_e1.hex_2b.Thm_SoberonConvexBody_Tensors_B_add_3
-- name    : SoberonConvexBody.Tensors.B_add_3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:52.081132+00:00
-- url     : https://prove2.me/theorems/e12b3d84-34ac-5130-9bb4-dbd2a57cd093
-- title:
--   Tensors: B add 3
-- statement:
--   The Tensors construction uses the B add 3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L72-L75
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L72-L75

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.B_add_3 (w x y z v : E4) :
    B w x (y + v) z = B w x y z + B w x v z := by sorry
