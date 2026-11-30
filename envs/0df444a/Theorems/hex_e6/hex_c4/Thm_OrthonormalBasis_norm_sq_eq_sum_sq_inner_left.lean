-- Prove2me | Theorems.hex_e6.hex_c4.Thm_OrthonormalBasis_norm_sq_eq_sum_sq_inner_left
-- name    : OrthonormalBasis.norm_sq_eq_sum_sq_inner_left
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:13:03.720472+00:00
-- url     : https://prove2.me/theorems/e6c41e4c-0542-4a99-83fb-653674ddc20b
-- title:
--   Orthonormal Basis: norm sq eq sum sq inner left
-- statement:
--   The source theorem `OrthonormalBasis.norm_sq_eq_sum_sq_inner_left` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LinearAlgebra.lean#L61-L64

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.PosDef



section mkContinuous₂

namespace LinearMap

variable {E F G 𝕜 : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] (f : E →ₗ[𝕜] F →ₗ[𝕜] G)

end LinearMap

end mkContinuous₂



open scoped InnerProductSpace

theorem OrthonormalBasis.norm_sq_eq_sum_sq_inner_left {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E) (x : E) :
    ‖x‖ ^ 2 = ∑ i, ⟪x, b i⟫_ℝ ^ 2 := by sorry
