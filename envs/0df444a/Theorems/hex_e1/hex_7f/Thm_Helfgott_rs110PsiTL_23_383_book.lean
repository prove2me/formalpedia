-- Prove2me | Theorems.hex_e1.hex_7f.Thm_Helfgott_rs110PsiTL_23_383_book
-- name    : Helfgott.rs110PsiTL_23_383_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T12:36:03.555868+00:00
-- url     : https://prove2.me/theorems/e17f6ca1-daca-5765-8a51-4f07bcad3268
-- title:
--   Schoenfeld (5.6b*) for e^23 <= x <= e^38.3 under finite RH (Rows23 rs75_piece).
-- statement:
--   Schoenfeld (5.6b*) for e^23 <= x <= e^38.3 under finite RH (Rows23 rs75_piece).
-- source:
--   RSBounds/Schoenfeld1976Rows23/Rows38/Rows4 (Helfgott arXiv:1501.05438, Schoenfeld 1976 Thm 7*).

import Mathlib

theorem Helfgott.rs110PsiTL_23_383_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 23 ≤ x → x ≤ Real.exp 38.3 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
