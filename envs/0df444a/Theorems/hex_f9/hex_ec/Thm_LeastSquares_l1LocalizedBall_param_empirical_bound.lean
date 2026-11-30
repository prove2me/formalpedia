-- Prove2me | Theorems.hex_f9.hex_ec.Thm_LeastSquares_l1LocalizedBall_param_empirical_bound
-- name    : LeastSquares.l1LocalizedBall_param_empirical_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:18:48.810174+00:00
-- url     : https://prove2.me/theorems/f9eca7b2-393b-547e-bfa9-baf554b47960
-- title:
--   Least Squares: l1 Localized Ball param empirical bound
-- statement:
--   Under column norm bound, functions in B_n(δ) correspond to Δ with ‖Δ‖₁ ≤ 2R and ‖Δ‖₁-controlled empirical norm
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L85-L98
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L85-L98

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1LocalizedBall_param_empirical_bound {d : ℕ} {R δ : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hcol : columnNormBound x) (hn : 0 < n)
    {h : (EuclideanSpace ℝ (Fin d)) → ℝ} (hh : h ∈ l1LocalizedBall d R δ θ_star x) :
    ∃ Δ : EuclideanSpace ℝ (Fin d), l1norm Δ ≤ 2 * R ∧
      (h = fun y => @inner ℝ _ _ Δ y) ∧
      empiricalNorm n (fun i => @inner ℝ _ _ Δ (x i)) ≤ min δ (l1norm Δ) := by sorry
