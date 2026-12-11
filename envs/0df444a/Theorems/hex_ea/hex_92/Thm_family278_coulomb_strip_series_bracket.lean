-- Prove2me | Theorems.hex_ea.hex_92.Thm_family278_coulomb_strip_series_bracket
-- name    : family278_coulomb_strip_series_bracket
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T14:39:23.393279+00:00
-- url     : https://prove2.me/theorems/ea92028d-afce-570b-9b41-fb5e251755a8
-- title:
--   The exact strip-series bracket in the Coulomb margin ledger
-- statement:
--   The real series with terms 20(1+n)^2 100^n/(2n)! converges. Its sum s lies strictly between 8480189 and 8480190. Consequently the polynomial 2(s+1) + 2(3s+3) + 6(s+1)^2 is strictly below 432000000000000. The polynomial occurs in the conditional strip derivative-constant argument for Family 278. This theorem concerns the infinite series and numerical substitution.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/1467d9cba8f2e4d8b641a1547e41bae0423d8dad/rows/278/margins/lean

import Mathlib
open scoped BigOperators

theorem family278_coulomb_strip_series_bracket :
    let a : ℕ → ℝ := fun n => 20 * (1 + (n : ℝ)) ^ 2 * 100 ^ n / ((2 * n).factorial : ℝ)
    let s := ∑' n, a n
    Summable a ∧ 8480189 < s ∧ s < 8480190 ∧
      2 * (s + 1) + 2 * (3 * s + 3) + 6 * (s + 1) ^ 2 < 432000000000000 := by sorry
