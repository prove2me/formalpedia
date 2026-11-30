-- Prove2me | Theorems.hex_fd.hex_80.Thm_LinearMap_eckartYoungMirsky_opNorm_lower_bound
-- name    : LinearMap.eckartYoungMirsky_opNorm_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:01.180661+00:00
-- url     : https://prove2.me/theorems/fd80d3ca-0344-5628-b4b7-33e3a6fcbeaf
-- title:
--   Linear Map: eckart Young Mirsky op Norm lower bound
-- statement:
--   The lower-bound half of the operator-norm Eckart-Young-Mirsky theorem.
--
--   With zero-based singular values, if `B` has rank at most `k`, then the operator-norm error
--   `‖T - B‖` is at least `T.singularValues k`, the first singular value not captured by a rank-`k`
--   truncation. This is the min-max obstruction in HDP Theorem 4.1.13.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L232-L264
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L232-L264

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem LinearMap.eckartYoungMirsky_opNorm_lower_bound
    (T B : E →ₗ[𝕜] F) {n k : ℕ} (hn : finrank 𝕜 E = n) (hk : k < n)
    (hB : finrank 𝕜 B.range ≤ k) :
    T.singularValues k ≤ ‖(T - B).toContinuousLinearMap‖ := by sorry
