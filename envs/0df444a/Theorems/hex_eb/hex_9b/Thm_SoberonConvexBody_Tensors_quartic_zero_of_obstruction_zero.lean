-- Prove2me | Theorems.hex_eb.hex_9b.Thm_SoberonConvexBody_Tensors_quartic_zero_of_obstruction_zero
-- name    : SoberonConvexBody.Tensors.quartic_zero_of_obstruction_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:35:29.662131+00:00
-- url     : https://prove2.me/theorems/eb9b13c9-5d52-47ac-859f-b7f1f314b1d6
-- title:
--   Tensors: quartic zero of obstruction zero
-- statement:
--   The quartic component is symmetric in all four columns.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L108-L144
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L108-L144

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

theorem SoberonConvexBody.Tensors.quartic_zero_of_obstruction_zero (tau : Real) (q : Fin 4 -> E4)
    (hz : obstruction tau q = 0) (i j k l : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    B (q i) (q j) (q k) (q l) = 0 := by sorry
