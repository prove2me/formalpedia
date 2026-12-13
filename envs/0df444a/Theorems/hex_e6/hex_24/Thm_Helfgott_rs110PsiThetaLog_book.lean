-- Prove2me | Theorems.hex_e6.hex_24.Thm_Helfgott_rs110PsiThetaLog_book
-- name    : Helfgott.rs110PsiThetaLog_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T09:42:47.708486+00:00
-- url     : https://prove2.me/theorems/e6244552-6d66-58dd-8e4c-f4336f2030c7
-- title:
--   RS110 main: psi/theta logarithmic error under finite RH
-- statement:
--   Under the finite-height Riemann hypothesis up to 1894438.5122, both |psi x - x| and |theta x - x| are below 0.0077629 x / log x for all x >= exp 22. This is the main theorem of package RS110 (Schoenfeld rows 22-313, 313-947, >=947 glued).
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Appendix C (Schoenfeld rows); RSBounds RS110

import Mathlib

theorem Helfgott.rs110PsiThetaLog_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 22 ≤ x →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
