-- Prove2me | Theorems.hex_fc.hex_ff.Thm_SoberonConvexBody_Tensors_abs_mixed_term_le
-- name    : SoberonConvexBody.Tensors.abs_mixed_term_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:08.843118+00:00
-- url     : https://prove2.me/theorems/fcff2c3f-4ae1-4cd7-8e1d-d6ed91bbcb3d
-- title:
--   Tensors: abs mixed term le
-- statement:
--   A mixed term controlled by a small coefficient.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L86-L93
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L86-L93

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.abs_mixed_term_le (w x y k : Real) (hk : 0 ≤ k) (hw : |w| ≤ k) :
    2 * |w * x * y| ≤ k * (x^2 + y^2) := by sorry
