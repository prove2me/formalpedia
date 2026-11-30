-- Prove2me | Theorems.hex_ef.hex_5c.Thm_LinearMap_IsSymmetric_eigenvectorBasis_mem_trailingEigenSubspace
-- name    : LinearMap.IsSymmetric.eigenvectorBasis_mem_trailingEigenSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:11:26.925677+00:00
-- url     : https://prove2.me/theorems/ef5c1a33-4300-507f-9281-9fb418918060
-- title:
--   Is Symmetric: eigenvector Basis mem trailing Eigen Subspace
-- statement:
--   The eigenbasis vectors used to define `trailingEigenSubspace` belong to it.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L765-L769
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L765-L769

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

theorem LinearMap.IsSymmetric.eigenvectorBasis_mem_trailingEigenSubspace {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) (j : Fin (n - i.1)) :
    hT.eigenvectorBasis hn (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j) ∈
      hT.trailingEigenSubspace hn i := by sorry
