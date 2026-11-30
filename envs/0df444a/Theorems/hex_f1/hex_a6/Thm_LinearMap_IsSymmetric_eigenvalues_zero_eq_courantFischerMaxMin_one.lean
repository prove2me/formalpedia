-- Prove2me | Theorems.hex_f1.hex_a6.Thm_LinearMap_IsSymmetric_eigenvalues_zero_eq_courantFischerMaxMin_one
-- name    : LinearMap.IsSymmetric.eigenvalues_zero_eq_courantFischerMaxMin_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:23.573042+00:00
-- url     : https://prove2.me/theorems/f1a63e97-617d-5c25-8494-142a8d200f14
-- title:
--   Is Symmetric: eigenvalues zero eq courant Fischer Max Min one
-- statement:
--   One-dimensional endpoint of the `max_dim min` side of HDP Theorem 4.1.6: the largest sorted
--   eigenvalue is the Courant-Fischer value obtained by ranging over lines.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1247-L1255
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1247-L1255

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

theorem LinearMap.IsSymmetric.eigenvalues_zero_eq_courantFischerMaxMin_one {n : ℕ} [Nontrivial E]
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    hT.eigenvalues hn 0 = LinearMap.courantFischerMaxMin T 1 := by sorry
