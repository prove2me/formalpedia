-- Prove2me | Theorems.hex_fd.hex_45.Thm_Helfgott_rs110PsiThetaLog_ge947_book
-- name    : Helfgott.rs110PsiThetaLog_ge947_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T10:17:26.981512+00:00
-- url     : https://prove2.me/theorems/fd45db7e-7e52-5acf-9a81-b2e9bef9e787
-- title:
--   Schoenfeld 1976 (5.6b*) for x >= e^947 under finite RH through 1894438.5122 (Rows4 quartic + Rows2 quadratic).
-- statement:
--   Schoenfeld 1976 (5.6b*) for x >= e^947 under finite RH through 1894438.5122 (Rows4 quartic + Rows2 quadratic).
-- source:
--   RSBounds/Schoenfeld1976PsiThetaLog.lean::psiThetaLog and Schoenfeld1976Rows22/Rows6/Rows4 (Helfgott arXiv:1501.05438, Schoenfeld 1976 Thm 7* (5.6b*)).

import Mathlib

theorem Helfgott.rs110PsiThetaLog_ge947_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 947 ≤ x →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
