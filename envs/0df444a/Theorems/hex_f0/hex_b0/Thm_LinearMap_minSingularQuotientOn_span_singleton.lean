-- Prove2me | Theorems.hex_f0.hex_b0.Thm_LinearMap_minSingularQuotientOn_span_singleton
-- name    : LinearMap.minSingularQuotientOn_span_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:57.724156+00:00
-- url     : https://prove2.me/theorems/f0b031e7-0ea5-576f-ae94-318cff4d93c3
-- title:
--   Linear Map: min Singular Quotient On span singleton
-- statement:
--   The minimum singular quotient over a nonzero line is the generator's singular quotient.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L498-L508
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L498-L508

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.minSingularQuotientOn_span_singleton [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) {x : E} (hx : x ≠ 0) :
    minSingularQuotientOn T (𝕜 ∙ x) = singularQuotient T x := by sorry
