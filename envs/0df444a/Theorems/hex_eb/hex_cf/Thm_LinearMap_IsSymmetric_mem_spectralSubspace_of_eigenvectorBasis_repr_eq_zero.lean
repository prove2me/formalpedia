-- Prove2me | Theorems.hex_eb.hex_cf.Thm_LinearMap_IsSymmetric_mem_spectralSubspace_of_eigenvectorBasis_repr_eq_zero
-- name    : LinearMap.IsSymmetric.mem_spectralSubspace_of_eigenvectorBasis_repr_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:44.477893+00:00
-- url     : https://prove2.me/theorems/ebcfe7b5-c396-54ae-ad4b-5292c7b9b248
-- title:
--   Is Symmetric: mem spectral Subspace of eigenvector Basis repr eq zero
-- statement:
--   If all coordinates outside the selected eigenvalue set vanish, then the vector belongs to the
--   corresponding spectral subspace.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L255-L275
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L255-L275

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

theorem LinearMap.IsSymmetric.mem_spectralSubspace_of_eigenvectorBasis_repr_eq_zero {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {I : Set ℝ} {x : E}
    (hzero : ∀ j : Fin n, hA.eigenvalues hn j ∉ I →
      (hA.eigenvectorBasis hn).repr x j = 0) :
    x ∈ hA.spectralSubspace hn I := by sorry
