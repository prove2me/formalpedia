-- Prove2me | Theorems.hex_e4.hex_d7.Thm_SoberonConvexBody_Tensors_zero_has_unique_active
-- name    : SoberonConvexBody.Tensors.zero_has_unique_active
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:36:03.621152+00:00
-- url     : https://prove2.me/theorems/e4d73b38-1b2d-4f4e-954e-f7ea12a39efe
-- title:
--   Tensors: zero has unique active
-- statement:
--   Precisely one first coordinate is active at an unperturbed zero.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L176-L406
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L176-L406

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

theorem SoberonConvexBody.Tensors.zero_has_unique_active (q : Fin 4 -> E4) (hq : IsONFrame q)
    (hz : obstruction 0 q = 0) :
    ∃ j : Fin 4, q j 0 ≠ 0 ∧ forall i, i ≠ j -> q i 0 = 0 := by sorry
