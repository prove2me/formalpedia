-- Prove2me | Theorems.hex_dd.hex_6e.Thm_Prove2MeFractionalGrid_exact_fractional_value
-- name    : Prove2MeFractionalGrid.exact_fractional_value
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:52:09.602243+00:00
-- url     : https://prove2.me/theorems/dd6e50ba-57bf-59b1-ad37-2e563b1cd169
-- title:
--   Exact square-grid value with the source parity thresholds
-- statement:
--   At each even n ≥ 4, the fractional general position number equals the maximum of 2(n²−2t(t+1))/(2n−2t−1) over integer t from zero to n/2 inclusive. At each odd n ≥ 3 it equals the maximum of the two checkerboard values with corner cutoff s = t and t+1, where t = n−1−floor(sqrt((n²−1)/2)). [Original source](https://arxiv.org/html/2501.19385v5#S5.SS4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/fractional-general-position-square-grids/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/fractional-general-position-square-grids/AUDIT.md)
-- source:
--   General position survey, arXiv:2501.19385v5, Theorem 5.37 and Conjecture 5.38, https://arxiv.org/html/2501.19385v5#S5.SS4

import Definitions.hex_e6.hex_33.Def_Prove2MeFractionalGrid

open Prove2MeFractionalGrid

open scoped BigOperators

theorem Prove2MeFractionalGrid.exact_fractional_value :
    (∀ n : ℕ, 4 ≤ n → Even n →
      fractional n = (Finset.univ : Finset (Fin (n/2+1))).sup' Finset.univ_nonempty
        (fun t => 2 * ((n : ℝ)^2 - 2*(t.val : ℝ)*(t.val+1)) /
          (2*(n : ℝ)-2*t.val-1))) ∧
    (∀ n : ℕ, 3 ≤ n → Odd n →
      let t := n-1-Nat.sqrt ((n^2-1)/2)
      fractional n = max (checkerboardValue n t) (checkerboardValue n (t+1))) := by sorry
