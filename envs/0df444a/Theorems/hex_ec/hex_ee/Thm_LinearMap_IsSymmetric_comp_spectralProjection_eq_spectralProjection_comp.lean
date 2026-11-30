-- Prove2me | Theorems.hex_ec.hex_ee.Thm_LinearMap_IsSymmetric_comp_spectralProjection_eq_spectralProjection_comp
-- name    : LinearMap.IsSymmetric.comp_spectralProjection_eq_spectralProjection_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:40.598149+00:00
-- url     : https://prove2.me/theorems/ecee7382-906a-58d6-bbf5-494ca4866214
-- title:
--   Is Symmetric: comp spectral Projection eq spectral Projection comp
-- statement:
--   A self-adjoint operator commutes with each of its spectral projections.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L186-L205
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L186-L205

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

theorem LinearMap.IsSymmetric.comp_spectralProjection_eq_spectralProjection_comp {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) (I : Set ℝ) :
    A.comp (hA.spectralProjection hn I) =
      (hA.spectralProjection hn I).comp A := by sorry
