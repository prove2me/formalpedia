-- Prove2me | Theorems.hex_f9.hex_28.Thm_DynThreshRD_ratio_delta_method
-- name    : DynThreshRD.ratio_delta_method
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:52.579816+00:00
-- url     : https://prove2.me/theorems/f928f0ae-8458-55d6-8f65-cc4002cbec36
-- title:
--   Lemma D.4 (corrected: remainders o_p((n h_n)^{-1/2}) and n h_n → ∞) — delta method for a ratio of bias-expanded estimators
-- statement:
--   Let h_n > 0 with h_n = O(n^{-1/5}) and n h_n → ∞, and let X_n = x + b_x h_n^2 + U_n/√(n h_n) + r_{x,n} and Y_n = y + b_y h_n^2 + V_n/√(n h_n) + r_{y,n} be real random variables, where (U_n, V_n) converges weakly to a centered bivariate Gaussian with covariance matrix S, r_{x,n} = o_p((n h_n)^{-1/2}), r_{y,n} = o_p((n h_n)^{-1/2}) and y ≠ 0. Then √(n h_n)(X_n/Y_n - x/y - h_n^2 (b_x/y - x b_y/y^2)) converges in distribution to N(0, y^{-2}(Var U + (x^2/y^2) Var V - (2x/y) Cov(U, V))).
--
--   Differences from the source:
--   - correction: r_{x,n} = o_p(√(n h_n)) and r_{y,n} = o_p(√(n h_n)) → r_{x,n}, r_{y,n} = o_p((n h_n)^{-1/2}), and n h_n → ∞; reason: counterexample to the printed lemma: h_n = n^{-1/5}, x = b_x = b_y = 0, y = 1, U_n = V_n = 0 (S = 0), r_{x,n} = 1 = o_p(n^{2/5}), r_{y,n} = 0; then √(n h_n)(X_n/Y_n - 0) = n^{2/5} → ∞; the proof (p. 67) multiplies the remainders by √(n h_n) and treats the products as o_p(1); with h_n = 1/n (allowed) the linearization fails, and Y_n →p y needs n h_n → ∞; excluded cases: remainders not o_p((n h_n)^{-1/2}) and bandwidths with n h_n not tending to ∞
--   - encoding: real-valued random variables; (U_n, V_n) converges weakly to a zero-mean bivariate Gaussian (U, V) → X_n, Y_n measurable on the n-th probability space; the limit is multivariateGaussian 0 S with S positive semidefinite (possibly degenerate), Var U = S_00, Var V = S_11, Cov(U, V) = S_01; o_p as in the Asymptotics definition; reason: standard encoding
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Lemma D.4, p. 67

import Definitions.hex_e1.hex_a2.Def_DynThreshRD_Asymptotics

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Asymptotics

namespace DynThreshRD

/-- Lemma D.4, Ghosh and Wager, arXiv:2512.15244v2, p. 67 (corrected: remainders
`o_p((n h_n)^{-1/2})` instead of `o_p(√(n h_n))`, and `n h_n → ∞`): if
`X_n = x + b_x h_n^2 + U_n/√(n h_n) + r_{x,n}`, `Y_n = y + b_y h_n^2 + V_n/√(n h_n) + r_{y,n}`,
`(U_n, V_n)` converges weakly to a centered bivariate Gaussian with covariance `S`, and `y ≠ 0`,
then `√(n h_n)(X_n/Y_n - x/y - h_n^2 (b_x/y - x b_y/y^2))` converges in distribution to
`N(0, y^{-2}(Var U + (x^2/y^2) Var V - (2x/y) Cov(U, V)))`. -/
theorem ratio_delta_method {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (h : ℕ → ℝ) (hpos : ∀ n, 0 < h n)
    (hO : h =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 5)))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (X Y U V rx ry : ∀ n, Ω n → ℝ) (x y bx byy : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hXm : ∀ n, Measurable (X n)) (hYm : ∀ n, Measurable (Y n))
    (hX : ∀ n ω, X n ω = x + bx * h n ^ 2 + U n ω / Real.sqrt ((n : ℝ) * h n) + rx n ω)
    (hY : ∀ n ω, Y n ω = y + byy * h n ^ 2 + V n ω / Real.sqrt ((n : ℝ) * h n) + ry n ω)
    (hS : S.PosSemidef) (hUV : ConvInDistNormal2 μ U V S)
    (hrx : LittleOP μ rx (fun n => ((n : ℝ) * h n) ^ (-(1 : ℝ) / 2)))
    (hry : LittleOP μ ry (fun n => ((n : ℝ) * h n) ^ (-(1 : ℝ) / 2)))
    (hy : y ≠ 0) :
    ConvInDistNormal μ
      (fun n ω => Real.sqrt ((n : ℝ) * h n) *
        (X n ω / Y n ω - x / y - h n ^ 2 * (bx / y - x * byy / y ^ 2)))
      (1 / y ^ 2 * (S 0 0 + x ^ 2 / y ^ 2 * S 1 1 - 2 * x / y * S 0 1)) := by sorry

end DynThreshRD
