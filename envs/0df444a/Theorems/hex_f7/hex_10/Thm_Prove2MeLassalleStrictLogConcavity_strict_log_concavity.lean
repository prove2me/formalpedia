-- Prove2me | Theorems.hex_f7.hex_10.Thm_Prove2MeLassalleStrictLogConcavity_strict_log_concavity
-- name    : Prove2MeLassalleStrictLogConcavity.strict_log_concavity
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:23:51.024071+00:00
-- url     : https://prove2.me/theorems/f71081c5-6f39-509d-b9b1-7ea73b32f217
-- title:
--   Strict inequality at every internal index
-- statement:
--   For every k≥0 and 2≤j≤2k, consider permutations of length 2k+1 with exactly one preimage under West’s stack-sorting map. Let A(j) count those starting at j. Then A(j−1)A(j+1)<A(j)². [Original source](https://arxiv.org/pdf/1809.01340#page=18) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/defant-engen-miller-lassalle/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/defant-engen-miller-lassalle/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/defant-engen-miller-lassalle/FORMALIZATION.md)
-- source:
--   Defant, Engen and Miller, Stack-Sorting, Set Partitions, and Lassalle’s Sequence, Conjecture 7.1, https://arxiv.org/pdf/1809.01340#page=18

import Definitions.hex_f3.hex_d7.Def_Prove2MeLassalleStrictLogConcavity

open Prove2MeLassalleStrictLogConcavity

open scoped BigOperators

theorem Prove2MeLassalleStrictLogConcavity.strict_log_concavity (k j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 2*k) :
    row k (j-1) * row k (j+1) < (row k j)^2 := by sorry
