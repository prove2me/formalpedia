-- Prove2me | Theorems.hex_f4.hex_e0.Thm_LinearMap_eckartYoungMirsky_opNorm_lower_bound_of_finrank_range_eq
-- name    : LinearMap.eckartYoungMirsky_opNorm_lower_bound_of_finrank_range_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:35.201145+00:00
-- url     : https://prove2.me/theorems/f4e03d37-5ebb-5d85-9eaf-165b9d5003e8
-- title:
--   Linear Map: eckart Young Mirsky op Norm lower bound of finrank range eq
-- statement:
--   Exact-rank approximants satisfy the same Eckart-Young-Mirsky lower bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L267-L271
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L267-L271

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem LinearMap.eckartYoungMirsky_opNorm_lower_bound_of_finrank_range_eq
    (T B : E →ₗ[𝕜] F) {n k : ℕ} (hn : finrank 𝕜 E = n) (hk : k < n)
    (hB : finrank 𝕜 B.range = k) :
    T.singularValues k ≤ ‖(T - B).toContinuousLinearMap‖ := by sorry
