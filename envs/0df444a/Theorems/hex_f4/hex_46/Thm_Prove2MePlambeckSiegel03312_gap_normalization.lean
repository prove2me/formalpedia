-- Prove2me | Theorems.hex_f4.hex_46.Thm_Prove2MePlambeckSiegel03312_gap_normalization
-- name    : Prove2MePlambeckSiegel03312.gap_normalization
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:52:28.285651+00:00
-- url     : https://prove2.me/theorems/f4465742-23e0-5766-97ce-b3d2a8e3133b
-- title:
--   Exact normalization of all triple-heap positions
-- statement:
--   For all nonnegative gap coordinates (a,d,e) representing the sorted heaps (a,a+d,a+d+e), the outcome is unchanged by separate threshold-period normalizations at (19,6), (15,3), and (8,3). Zero-size heaps are allowed as padding. [Original source](https://arxiv.org/abs/math/0609825) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/plambeck-siegel-03312/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/plambeck-siegel-03312/AUDIT.md)
-- source:
--   Plambeck–Siegel, Appendix A.4 and Figure 7; restated as Liang Open Problem 6.1 (https://arxiv.org/abs/2611.29198v1), https://arxiv.org/abs/math/0609825

import Definitions.hex_c1.hex_e9.Def_Prove2MePlambeckSiegel03312

open Prove2MePlambeckSiegel03312

open scoped BigOperators

theorem Prove2MePlambeckSiegel03312.gap_normalization (a d e : ℕ) :
    winning (triple a d e) ↔ winning (triple (normalize 19 6 a) (normalize 15 3 d) (normalize 8 3 e)) := by sorry
