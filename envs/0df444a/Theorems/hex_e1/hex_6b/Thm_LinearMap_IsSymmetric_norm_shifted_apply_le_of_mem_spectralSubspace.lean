-- Prove2me | Theorems.hex_e1.hex_6b.Thm_LinearMap_IsSymmetric_norm_shifted_apply_le_of_mem_spectralSubspace
-- name    : LinearMap.IsSymmetric.norm_shifted_apply_le_of_mem_spectralSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:55.440837+00:00
-- url     : https://prove2.me/theorems/e16b73f4-9254-522d-9329-54d17816491e
-- title:
--   Is Symmetric: norm shifted apply le of mem spectral Subspace
-- statement:
--   If all selected eigenvalues lie in `[c - r, c + r]`, then the centered operator
--   `A - cI` has norm at most `r` on the corresponding spectral subspace.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L335-L379
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L335-L379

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

theorem LinearMap.IsSymmetric.norm_shifted_apply_le_of_mem_spectralSubspace {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) {I : Set ℝ} {c r : ℝ} (hr : 0 ≤ r)
    (hI : ∀ i : Fin n, hA.eigenvalues hn i ∈ I →
      |hA.eigenvalues hn i - c| ≤ r) {x : E}
    (hx : x ∈ hA.spectralSubspace hn I) :
    ‖(A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) x‖ ≤ r * ‖x‖ := by sorry
