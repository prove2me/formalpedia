-- Prove2me | Theorems.hex_dd.hex_62.Thm_LinearMap_IsSymmetric_eigenvalues_trailingEigenSubspace_index_le
-- name    : LinearMap.IsSymmetric.eigenvalues_trailingEigenSubspace_index_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:05.798757+00:00
-- url     : https://prove2.me/theorems/dd6289e9-a2c4-50a7-bec6-7ac2304dfb0b
-- title:
--   Is Symmetric: eigenvalues trailing Eigen Subspace index le
-- statement:
--   The eigenvalues attached to the trailing eigenspace are all at most the starting index `i`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L819-L827
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L819-L827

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

theorem LinearMap.IsSymmetric.eigenvalues_trailingEigenSubspace_index_le {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) (j : Fin (n - i.1)) :
    hT.eigenvalues hn (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j) ≤
      hT.eigenvalues hn i := by sorry
