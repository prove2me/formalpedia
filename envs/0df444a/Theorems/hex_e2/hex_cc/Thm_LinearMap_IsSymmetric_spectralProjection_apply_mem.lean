-- Prove2me | Theorems.hex_e2.hex_cc.Thm_LinearMap_IsSymmetric_spectralProjection_apply_mem
-- name    : LinearMap.IsSymmetric.spectralProjection_apply_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:06.337043+00:00
-- url     : https://prove2.me/theorems/e2cc667d-7826-559a-bdee-5d902806511d
-- title:
--   Is Symmetric: spectral Projection apply mem
-- statement:
--   The spectral projection lands in its spectral subspace.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L494-L498
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L494-L498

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
open LinearMap.IsSymmetric
variable {A B : E →ₗ[𝕜] E}

theorem LinearMap.IsSymmetric.spectralProjection_apply_mem {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) (x : E) :
    hA.spectralProjection hn I x ∈ hA.spectralSubspace hn I := by sorry
