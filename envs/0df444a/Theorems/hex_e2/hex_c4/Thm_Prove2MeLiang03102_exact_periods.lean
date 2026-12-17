-- Prove2me | Theorems.hex_e2.hex_c4.Thm_Prove2MeLiang03102_exact_periods
-- name    : Prove2MeLiang03102.exact_periods
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:50:16.113422+00:00
-- url     : https://prove2.me/theorems/e2c414b6-51e4-5f08-9974-9937c632f9c4
-- title:
--   Least bulk diagonal and eventual edge periods
-- statement:
--   For the fixed prefix, the least positive bulk diagonal period is four, uniformly over gaps. Along the edge with the smaller variable size two the least positive eventual gap period is five. [Original source](https://arxiv.org/pdf/2611.29198v1#page=9) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/liang-slice-period/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/liang-slice-period/AUDIT.md)
-- source:
--   Kai Liang, Conjecture 4.3 and Definition 4.2, three-heap slice of game 0.3102, https://arxiv.org/pdf/2611.29198v1#page=9

import Definitions.hex_90.hex_b8.Def_Prove2MeLiang03102

open Prove2MeLiang03102

open scoped BigOperators

theorem Prove2MeLiang03102.exact_periods :
    IsLeast {p | 0 < p ∧ DiagonalPeriod p} 4 ∧
    IsLeast {p | 0 < p ∧ EdgePeriod p} 5 := by sorry
