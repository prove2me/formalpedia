-- Prove2me | Theorems.hex_e3.hex_3a.Thm_LinearMap_singularCourantFischerMaxMin_finrank
-- name    : LinearMap.singularCourantFischerMaxMin_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:44:41.948316+00:00
-- url     : https://prove2.me/theorems/e33aa11f-9bc2-5367-a7dc-a017ffaefafa
-- title:
--   Linear Map: singular Courant Fischer Max Min finrank
-- statement:
--   Full-dimensional endpoint of the singular `max_dim min` quantity: maximizing the minimum over
--   all full-dimensional subspaces is the global singular-quotient infimum.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L579-L604
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L579-L604

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.singularCourantFischerMaxMin_finrank [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] F) :
    singularCourantFischerMaxMin T (finrank 𝕜 E) =
      ⨅ x : { x : E // x ≠ 0 }, singularQuotient T x := by sorry
