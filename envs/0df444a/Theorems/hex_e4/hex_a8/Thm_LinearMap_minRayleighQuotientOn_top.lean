-- Prove2me | Theorems.hex_e4.hex_a8.Thm_LinearMap_minRayleighQuotientOn_top
-- name    : LinearMap.minRayleighQuotientOn_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:37.963953+00:00
-- url     : https://prove2.me/theorems/e4a801da-eb8b-5495-a730-92f7fcb846f7
-- title:
--   Linear Map: min Rayleigh Quotient On top
-- statement:
--   On the full subspace, the subspace infimum is the global Rayleigh infimum.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L211-L227
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L211-L227

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.minRayleighQuotientOn_top [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] E) :
    minRayleighQuotientOn T (⊤ : Submodule 𝕜 E) =
      ⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by sorry
