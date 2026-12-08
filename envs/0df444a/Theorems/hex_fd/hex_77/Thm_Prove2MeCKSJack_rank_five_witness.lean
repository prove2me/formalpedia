-- Prove2me | Theorems.hex_fd.hex_77.Thm_Prove2MeCKSJack_rank_five_witness
-- name    : Prove2MeCKSJack.rank_five_witness
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:42:14.639391+00:00
-- url     : https://prove2.me/theorems/fd771487-1f59-5a7c-9fb3-5e85963b1218
-- title:
--   The original rank-five witness at target parameter three halves
-- statement:
--   At rank five and authors’ parameter τ=3/2, the normalized Jack difference at (3,2) and (3,1,1) lies outside the source Schur semiring. [Original source](https://arxiv.org/html/2509.19649v2#S4.SS2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-khare-sahi-jack/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-khare-sahi-jack/REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-khare-sahi-jack/SOURCE_BRIDGE.md)
-- source:
--   Chen, Khare and Sahi, Majorization via positivity of Jack and Macdonald polynomial differences, Conjecture 4, equation (4.5), https://arxiv.org/html/2509.19649v2#S4.SS2

import Definitions.hex_28.hex_64.Def_Prove2MeCKSJack

open Prove2MeCKSJack

open scoped BigOperators

theorem Prove2MeCKSJack.rank_five_witness :
    ∃ F : FunctionFamily 5, HallFamily 5 5 (jackWeight (3/2)) F ∧ Outside F := by sorry
