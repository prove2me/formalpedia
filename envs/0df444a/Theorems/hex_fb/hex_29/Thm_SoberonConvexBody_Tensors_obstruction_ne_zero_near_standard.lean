-- Prove2me | Theorems.hex_fb.hex_29.Thm_SoberonConvexBody_Tensors_obstruction_ne_zero_near_standard
-- name    : SoberonConvexBody.Tensors.obstruction_ne_zero_near_standard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:24.121676+00:00
-- url     : https://prove2.me/theorems/fb294de6-c68e-5371-b51d-1edde5ff7735
-- title:
--   Tensors: obstruction ne zero near standard
-- statement:
--   No perturbed zero can occur in the displayed neighborhood of the
--   identity. This stronger local statement does not require orthonormality.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L149-L192
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L149-L192

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.obstruction_ne_zero_near_standard (tau : Real) (q : Fin 4 -> E4)
    (ht : 0 < tau) (ht' : tau < 1 / 4)
    (hq : q ∈ tensorIdentityNeighborhood) : obstruction tau q ≠ 0 := by sorry
