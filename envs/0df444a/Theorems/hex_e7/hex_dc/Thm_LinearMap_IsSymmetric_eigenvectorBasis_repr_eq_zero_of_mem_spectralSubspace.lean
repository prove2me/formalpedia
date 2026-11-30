-- Prove2me | Theorems.hex_e7.hex_dc.Thm_LinearMap_IsSymmetric_eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace
-- name    : LinearMap.IsSymmetric.eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:24:57.597067+00:00
-- url     : https://prove2.me/theorems/e7dcb66b-5cc6-5192-8e15-1dd0d487deff
-- title:
--   Is Symmetric: eigenvector Basis repr eq zero of mem spectral Subspace
-- statement:
--   Coordinates outside the selected eigenvalue set vanish for vectors in a spectral subspace.
--   This is the spectral-subspace analogue of the leading/trailing support lemmas used in the
--   Courant-Fischer proof.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L228-L249
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L228-L249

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

theorem LinearMap.IsSymmetric.eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {I : Set ℝ}
    {j : Fin n} (hj : hA.eigenvalues hn j ∉ I) {x : E}
    (hx : x ∈ hA.spectralSubspace hn I) :
    (hA.eigenvectorBasis hn).repr x j = 0 := by sorry
