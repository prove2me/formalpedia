-- Prove2me | Theorems.hex_ec.hex_d4.Thm_Submodule_exists_span_singleton_eq_of_finrank_eq_one
-- name    : Submodule.exists_span_singleton_eq_of_finrank_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:10:28.022363+00:00
-- url     : https://prove2.me/theorems/ecd46e09-82d6-50de-8ee7-bf926f3a85a6
-- title:
--   Submodule: exists span singleton eq of finrank eq one
-- statement:
--   A one-dimensional subspace is the span of any nonzero vector it contains.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L70-L81
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L70-L81

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]

theorem Submodule.exists_span_singleton_eq_of_finrank_eq_one (U : Submodule 𝕜 E)
    (hU : finrank 𝕜 U = 1) :
    ∃ x : E, x ∈ U ∧ x ≠ 0 ∧ 𝕜 ∙ x = U := by sorry
