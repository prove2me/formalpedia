-- Prove2me | Theorems.hex_f2.hex_f4.Thm_LinearMap_IsSymmetric_finrank_trailingEigenSubspace
-- name    : LinearMap.IsSymmetric.finrank_trailingEigenSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:11:03.663152+00:00
-- url     : https://prove2.me/theorems/f2f41792-a193-509a-8d18-0b4295e7235b
-- title:
--   Is Symmetric: finrank trailing Eigen Subspace
-- statement:
--   The trailing eigenspace has dimension `n - i`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L772-L780
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L772-L780

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
open LinearMap.IsSymmetric
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

theorem LinearMap.IsSymmetric.finrank_trailingEigenSubspace {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    finrank 𝕜 (hT.trailingEigenSubspace hn i) = n - i.1 := by sorry
