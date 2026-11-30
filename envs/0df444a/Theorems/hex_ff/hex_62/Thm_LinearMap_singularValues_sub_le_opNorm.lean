-- Prove2me | Theorems.hex_ff.hex_62.Thm_LinearMap_singularValues_sub_le_opNorm
-- name    : LinearMap.singularValues_sub_le_opNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:48.587373+00:00
-- url     : https://prove2.me/theorems/ff622954-4713-550c-ab09-0d0563b05a6d
-- title:
--   Linear Map: singular Values sub le op Norm
-- statement:
--   One side of Weyl's singular-value inequality: the `i`th decreasing singular value of `A` is at
--   most the corresponding singular value of `B`, up to the operator norm of `A - B`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L1040-L1058
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L1040-L1058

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
variable [FiniteDimensional 𝕜 F]

theorem LinearMap.singularValues_sub_le_opNorm
    (A B : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    A.singularValues i - B.singularValues i ≤ ‖(A - B).toContinuousLinearMap‖ := by sorry
