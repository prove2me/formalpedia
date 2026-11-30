-- Prove2me | Theorems.hex_fa.hex_79.Thm_Submodule_starProjection_eq_sum_rankOne
-- name    : Submodule.starProjection_eq_sum_rankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:43:47.283402+00:00
-- url     : https://prove2.me/theorems/fa7954dd-f42e-509c-80d8-d679b2e9e859
-- title:
--   Submodule: star Projection eq sum rank One
-- statement:
--   Orthogonal projection onto `U`, as an endomorphism, is the sum of rank-one projections associated
--   to an orthonormal basis of `U`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L733-L736
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L733-L736

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]

theorem Submodule.starProjection_eq_sum_rankOne (b : OrthonormalBasis ι 𝕜 U) :
    U.starProjection =
      ∑ i : ι, InnerProductSpace.rankOne 𝕜 (b i : E) (b i : E) := by sorry
