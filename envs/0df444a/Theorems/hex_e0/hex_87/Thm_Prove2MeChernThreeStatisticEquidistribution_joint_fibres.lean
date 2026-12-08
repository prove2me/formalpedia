-- Prove2me | Theorems.hex_e0.hex_87.Thm_Prove2MeChernThreeStatisticEquidistribution_joint_fibres
-- name    : Prove2MeChernThreeStatisticEquidistribution.joint_fibres
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:46.107483+00:00
-- url     : https://prove2.me/theorems/e087b085-4372-523a-bbde-2f027dee13da
-- title:
--   The full joint distribution at every length
-- statement:
--   For every length, set of positions, and two nonnegative counts, the number of permutations avoiding 2134, 42153 and 24153 with that set of left-to-right minimum positions, that number of right-to-left maxima and that number of inverse descents equals the corresponding number replacing forbidden 2134 by 3124. [Original source](https://arxiv.org/html/2209.12137#S6) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chern-fu-lin-three-statistic/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chern-fu-lin-three-statistic/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/ChernFuLinThreeStatistic.lean)
-- source:
--   Chern, Fu and Lin, Conjecture 6.1, https://arxiv.org/html/2209.12137#S6

import Definitions.hex_ab.hex_e9.Def_Prove2MeChernThreeStatisticEquidistribution

open Prove2MeChernThreeStatisticEquidistribution

open scoped BigOperators

theorem Prove2MeChernThreeStatisticEquidistribution.joint_fibres (n : ℕ) (positions : Finset (Fin n)) (r d : ℕ) :
    fibreCount n ![2,1,3,4] positions r d = fibreCount n ![3,1,2,4] positions r d := by sorry
