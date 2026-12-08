-- Prove2me | Theorems.hex_f4.hex_d3.Thm_Prove2MeDiagonalMittagLeffler_strict_increase
-- name    : Prove2MeDiagonalMittagLeffler.strict_increase
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:37:49.801595+00:00
-- url     : https://prove2.me/theorems/f4d3509e-4a01-50e0-95a6-fd75ecf66e71
-- title:
--   Comparison at every pair of parameters in the unit interval
-- statement:
--   For every 0<α<β<1, the value E_{α,α}(−1) is strictly less than E_{β,β}(−1). [Original source](https://arxiv.org/pdf/2512.04940v1#page=14) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ferreira-simon-diagonal/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ferreira-simon-diagonal/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/FerreiraSimonDiagonal.lean)
-- source:
--   Ferreira and Simon, Mittag-Leffler functions and convex ordering, Remark 5(b), https://arxiv.org/pdf/2512.04940v1#page=14

import Definitions.hex_78.hex_8c.Def_Prove2MeDiagonalMittagLeffler

open Prove2MeDiagonalMittagLeffler

open scoped BigOperators

theorem Prove2MeDiagonalMittagLeffler.strict_increase (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    diagonal a < diagonal b := by sorry
