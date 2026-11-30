-- Prove2me | Theorems.hex_e1.hex_cf.Thm_LinearMap_eckartYoungMirsky_opNorm_rank_le_attained
-- name    : LinearMap.eckartYoungMirsky_opNorm_rank_le_attained
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:24:47.401062+00:00
-- url     : https://prove2.me/theorems/e1cfcc44-de4a-5c79-bc4a-c17b59dc0444
-- title:
--   Linear Map: eckart Young Mirsky op Norm rank le attained
-- statement:
--   Operator-norm Eckart-Young-Mirsky theorem in zero-based singular-value indexing: among all maps
--   with rank at most `k`, the optimal error is `T.singularValues k`, and it is attained by the
--   projection truncation onto the leading Gram eigenspace.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L334-L345
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L334-L345

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem LinearMap.eckartYoungMirsky_opNorm_rank_le_attained
    (T : E →ₗ[𝕜] F) {n k : ℕ} (hn : finrank 𝕜 E = n) (hk : k < n) :
    ∃ B : E →ₗ[𝕜] F,
      finrank 𝕜 B.range ≤ k ∧
        ‖(T - B).toContinuousLinearMap‖ = T.singularValues k ∧
          ∀ C : E →ₗ[𝕜] F, finrank 𝕜 C.range ≤ k →
            T.singularValues k ≤ ‖(T - C).toContinuousLinearMap‖ := by sorry
