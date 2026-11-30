-- Prove2me | Theorems.hex_f8.hex_12.Thm_Matrix_eckartYoungMirsky_hdp
-- name    : Matrix.eckartYoungMirsky_hdp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:47:03.341592+00:00
-- url     : https://prove2.me/theorems/f812d21a-1fdb-57d1-9e5b-827881762c22
-- title:
--   Matrix: eckart Young Mirsky hdp
-- statement:
--   HDP Theorem 4.1.13, Eckart-Young-Mirsky theorem, in matrix form.
--
--   If an `ι × κ` matrix `A` has rank `n` and `k ≤ n`, then the best operator-norm rank-`k`
--   approximation error is the zero-based singular value `A.singularValues k`, i.e. HDP's
--   `s_{k+1}`. The minimum is attained by a matrix of rank exactly `k`, and the competitors are also
--   required to have rank exactly `k`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L406-L430
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L406-L430

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem Matrix.eckartYoungMirsky_hdp
    (A : Matrix ι κ 𝕜) {n k : ℕ}
    (hArank : finrank 𝕜 A.toEuclideanLin.range = n) (hk : k ≤ n) :
    ∃ B : Matrix ι κ 𝕜,
      finrank 𝕜 B.toEuclideanLin.range = k ∧
        ‖(A.toEuclideanLin - B.toEuclideanLin).toContinuousLinearMap‖ = A.singularValues k ∧
          ∀ C : Matrix ι κ 𝕜, finrank 𝕜 C.toEuclideanLin.range = k →
            A.singularValues k ≤
              ‖(A.toEuclideanLin - C.toEuclideanLin).toContinuousLinearMap‖ := by sorry
