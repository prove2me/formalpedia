-- Prove2me | Theorems.hex_e6.hex_60.Thm_LinearMap_singularValues_eq_singularCourantFischerMinMax_sub
-- name    : LinearMap.singularValues_eq_singularCourantFischerMinMax_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:47.438333+00:00
-- url     : https://prove2.me/theorems/e6604c48-eda7-5823-ae5d-9324b1a28742
-- title:
--   Linear Map: singular Values eq singular Courant Fischer Min Max sub
-- statement:
--   Indexed `min_dim max` side of HDP Corollary 4.1.7, using zero-based `Fin n` indices:
--   the `i`th singular value is the smallest possible maximum singular quotient over
--   `(n - i)`-dimensional subspaces of the domain.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1435-L1490
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1435-L1490

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.singularValues_eq_singularCourantFischerMinMax_sub
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    T.singularValues i = singularCourantFischerMinMax T (n - i.1) := by sorry
