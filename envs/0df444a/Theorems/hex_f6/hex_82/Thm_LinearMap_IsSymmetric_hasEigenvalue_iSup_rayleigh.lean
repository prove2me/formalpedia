-- Prove2me | Theorems.hex_f6.hex_82.Thm_LinearMap_IsSymmetric_hasEigenvalue_iSup_rayleigh
-- name    : LinearMap.IsSymmetric.hasEigenvalue_iSup_rayleigh
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:18.403649+00:00
-- url     : https://prove2.me/theorems/f6824536-5a3a-5302-a73a-f548dfc35aa7
-- title:
--   Is Symmetric: has Eigenvalue i Sup rayleigh
-- statement:
--   The supremum of the Rayleigh quotient is an eigenvalue. This is the upper endpoint case behind
--   HDP Theorem 4.1.6.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1127-L1130
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1127-L1130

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

theorem LinearMap.IsSymmetric.hasEigenvalue_iSup_rayleigh [Nontrivial E] (hT : T.IsSymmetric) :
    Module.End.HasEigenvalue T
      (⨆ x : { x : E // x ≠ 0 }, RCLike.re ⟪T x, x⟫ / ‖(x : E)‖ ^ 2 : ℝ) := by sorry
