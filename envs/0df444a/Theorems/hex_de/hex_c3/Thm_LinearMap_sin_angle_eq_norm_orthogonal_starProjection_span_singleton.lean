-- Prove2me | Theorems.hex_de.hex_c3.Thm_LinearMap_sin_angle_eq_norm_orthogonal_starProjection_span_singleton
-- name    : LinearMap.sin_angle_eq_norm_orthogonal_starProjection_span_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:33.476758+00:00
-- url     : https://prove2.me/theorems/dec36706-aaf5-52cf-86c7-2d4d9fcf7282
-- title:
--   Linear Map: sin angle eq norm orthogonal star Projection span singleton
-- statement:
--   For unit vectors, the sine of their Euclidean angle is the norm of the orthogonal component of
--   one vector relative to the span of the other.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L88-L121
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L88-L121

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
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem LinearMap.sin_angle_eq_norm_orthogonal_starProjection_span_singleton
    {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.sin (InnerProductGeometry.angle x y) =
      ‖((ℝ ∙ y)ᗮ.starProjection x : V)‖ := by sorry
