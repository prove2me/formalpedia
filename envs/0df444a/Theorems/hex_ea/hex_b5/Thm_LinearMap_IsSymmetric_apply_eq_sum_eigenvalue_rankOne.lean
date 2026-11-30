-- Prove2me | Theorems.hex_ea.hex_b5.Thm_LinearMap_IsSymmetric_apply_eq_sum_eigenvalue_rankOne
-- name    : LinearMap.IsSymmetric.apply_eq_sum_eigenvalue_rankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:39.681863+00:00
-- url     : https://prove2.me/theorems/eab5056c-6e76-521c-8b13-7985ef255b95
-- title:
--   Is Symmetric: apply eq sum eigenvalue rank One
-- statement:
--   Rank-one spectral decomposition for a self-adjoint operator.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1272-L1303
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1272-L1303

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

theorem LinearMap.IsSymmetric.apply_eq_sum_eigenvalue_rankOne {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (x : E) :
    T x =
      ∑ i : Fin n,
        (((hT.eigenvalues hn i : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (hT.eigenvectorBasis hn i) (hT.eigenvectorBasis hn i)) x := by sorry
