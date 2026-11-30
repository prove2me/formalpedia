-- Prove2me | Theorems.hex_fa.hex_04.Thm_SoberonConvexBody_Tensors_perturbed_cubic_residual_elimination
-- name    : SoberonConvexBody.Tensors.perturbed_cubic_residual_elimination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:07.144341+00:00
-- url     : https://prove2.me/theorems/fa041890-3075-5ddb-9d05-04fff48739c3
-- title:
--   Tensors: perturbed cubic residual elimination
-- statement:
--   Concrete perturbed version of the residual identity.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L213-L227
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L213-L227

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.perturbed_cubic_residual_elimination
    (tau : Real) (q : Fin 4 -> E4) :
    3 * q 0 0 * A tau (q 1) (q 2) (q 3) =
      3 * q 1 0 * A tau (q 0) (q 2) (q 3) +
      3 * q 2 0 * A tau (q 0) (q 1) (q 3) +
      3 * q 3 0 * A tau (q 0) (q 1) (q 2) -
      2 * (q 1 0 * q 2 0 * mForm (q 0) (q 3) +
        q 1 0 * q 3 0 * mForm (q 0) (q 2) +
        q 2 0 * q 3 0 * mForm (q 0) (q 1)) +
      3 * tau * (q 0 0 * C (q 1) (q 2) (q 3) -
        q 1 0 * C (q 0) (q 2) (q 3) -
        q 2 0 * C (q 0) (q 1) (q 3) -
        q 3 0 * C (q 0) (q 1) (q 2)) := by sorry
