-- Prove2me | Theorems.hex_fa.hex_3f.Thm_Helfgott_psiThetaLog_book
-- name    : Helfgott.psiThetaLog_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T07:09:04.989551+00:00
-- url     : https://prove2.me/theorems/fa3f9e41-2298-5cdd-bda8-102c8f72d4f9
-- title:
--   (S): Schoenfeld 1976 Theorem 7* — psi and theta within 0.0077629x/log x
-- statement:
--   Assume every zero of the Riemann zeta function with 0 < Re < 1 and |Im| <= 1894438.5122 lies on the critical line. Then for every real x >= exp(22), both |psi(x) - x| and |theta(x) - x| are below 0.0077629 * x / log x, where psi and theta are Chebyshev's functions. This is display (5.6b*) of Schoenfeld (1976), Theorem 7*, with the finite Riemann hypothesis verification kept as an explicit premise; it is hypothesis (S) of the note mobius003.tex.
-- source:
--   https://github.com/Garald1/RSBounds (RSBounds/Schoenfeld1976TargetsExtra.lean; note mobius003.tex)

import Mathlib

theorem Helfgott.psiThetaLog_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
    ∀ x : ℝ, Real.exp 22 ≤ x →
      |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
      |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
