-- Prove2me | Theorems.hex_e9.hex_87.Thm_Helfgott_rs110PsiTL_170_313_book
-- name    : Helfgott.rs110PsiTL_170_313_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T12:36:29.296422+00:00
-- url     : https://prove2.me/theorems/e987a19a-4977-56ea-bcb4-a9fd374ae730
-- title:
--   Schoenfeld (5.6b*) for e^170 <= x <= e^313 under finite RH (Rows4 psiThetaLog_100_313).
-- statement:
--   Schoenfeld (5.6b*) for e^170 <= x <= e^313 under finite RH (Rows4 psiThetaLog_100_313).
-- source:
--   RSBounds/Schoenfeld1976Rows23/Rows38/Rows4 (Helfgott arXiv:1501.05438, Schoenfeld 1976 Thm 7*).

import Mathlib

theorem Helfgott.rs110PsiTL_170_313_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 170 ≤ x → x ≤ Real.exp 313 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
