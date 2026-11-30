-- Prove2me | Theorems.hex_fd.hex_d0.Thm_LinearMap_norm_toContinuousLinearMap_sub_rev
-- name    : LinearMap.norm_toContinuousLinearMap_sub_rev
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:00.502946+00:00
-- url     : https://prove2.me/theorems/fdd0be66-f865-5f82-b539-a4d794f32056
-- title:
--   Linear Map: norm to Continuous Linear Map sub rev
-- statement:
--   The operator norm is unchanged when reversing a linear-map subtraction.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L63-L68
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L63-L68

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]

theorem LinearMap.norm_toContinuousLinearMap_sub_rev (A B : E →ₗ[𝕜] F) :
    ‖(B - A).toContinuousLinearMap‖ = ‖(A - B).toContinuousLinearMap‖ := by sorry
