-- Prove2me | Theorems.hex_e9.hex_a5.Thm_LeastSquares_linearCoveringNumber_le_euclideanBall_d
-- name    : LeastSquares.linearCoveringNumber_le_euclideanBall_d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:02:58.43716+00:00
-- url     : https://prove2.me/theorems/e9a502d6-ff63-5b50-a5de-009cac343b17
-- title:
--   Least Squares: linear Covering Number le euclidean Ball d
-- statement:
--   Covering number bound via d-dimensional Euclidean ball when X has full column rank.
--
--       N(s, B_n(δ), ‖·‖_n) ≤ N(s√n, B_2^d(δ√n), ‖·‖_2)
--
--       The key insight is that range(X) is a d-dimensional subspace of ℝ^n, and
--       B_2^n(R) ∩ range(X) is isometric to B_2^d(R) via an orthonormal basis of range(X).
--
--       The proof uses the following steps:
--       1. linearCoveringNumber = coveringNumber of euclideanLocalizedBall
--       2. euclideanLocalizedBall = B_2^n(δ√n) ∩ range(X)
--       3. range(X) is a d-dimensional subspace (since X is injective)
--       4. Any d-dimensional subspace is isometrically isomorphic to ℝ^d
--       5. Under this isometry, B_2^n(R) ∩ range(X) maps to B_2^d(R)
--       6. Covering numbers are preserved under isometric bijections
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L473-L519
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L473-L519

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linearCoveringNumber_le_euclideanBall_d (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {s δ : ℝ}
    (hinj : Function.Injective (designMatrixMul x)) :
    linearCoveringNumber n d s δ x ≤
    coveringNumber (s * Real.sqrt n) (Metric.closedBall 0 (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin d))) := by sorry
