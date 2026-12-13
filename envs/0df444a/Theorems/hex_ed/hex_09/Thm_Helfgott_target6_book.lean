-- Prove2me | Theorems.hex_ed.hex_09.Thm_Helfgott_target6_book
-- name    : Helfgott.target6_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T09:48:26.662481+00:00
-- url     : https://prove2.me/theorems/ed093e25-3e5a-598f-9b4f-13297aa15fb5
-- title:
--   mobius003 target with WeightSumBound explicit
-- statement:
--   The mobius003 glue theorem with the von Mangoldt weight-sum input exposed as an explicit premise: from (S), (P), (M), (m), the weight-sum bound and the finite RH one gets the Ramare-Mobius 0.03/log x bound. The remaining hidden input is GHBounds.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Appendix A; RSBounds RS99/RS94

import Mathlib

theorem Helfgott.target6_book :
    ((∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 22 ≤ x →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
        |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x) →
    (∀ x : ℝ, 1500 ≤ x → x ≤ 10 ^ 10 → |Chebyshev.psi x - x| ≤ 4 / 5 * Real.sqrt x) →
    (∀ n : ℕ, 33 ≤ n → n ≤ 10 ^ 9 →
      10 ^ 6 * (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k) ^ 2 ≤ 326041 * (n : ℤ)) →
    (∀ n : ℕ, 11815 ≤ n → n ≤ 6 * 10 ^ 5 →
      |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03) →
    (∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ 20 →
      ∑ k ∈ Finset.Icc 2 n, |(ArithmeticFunction.vonMangoldt k : ℝ) - 1| ≤ 2 * ((n : ℝ) - 1)) →
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
    ∀ x : ℝ, 11815 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x := by sorry
