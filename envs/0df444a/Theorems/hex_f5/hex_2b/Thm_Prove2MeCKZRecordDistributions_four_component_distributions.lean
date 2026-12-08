-- Prove2me | Theorems.hex_f5.hex_2b.Thm_Prove2MeCKZRecordDistributions_four_component_distributions
-- name    : Prove2MeCKZRecordDistributions.four_component_distributions
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:45:06.292537+00:00
-- url     : https://prove2.me/theorems/f52badec-31a9-5d94-bd83-399a43dda382
-- title:
--   Four restrictions decreasing from one record
-- statement:
--   At every positive length and every record count j≥1, the right-maximum and left-minimum counts on reducible permutations, and the left-maximum and right-minimum counts on irreducible permutations, weakly decrease from j to j+1. [Original source](https://arxiv.org/html/2404.18517v1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-kitaev-zhang-records/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-kitaev-zhang-records/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/CKZBridge.lean)
-- source:
--   Chen, Kitaev and Zhang, Distributions of statistics on separable permutations, Conjectures 1 and 3, https://arxiv.org/html/2404.18517v1

import Definitions.hex_6a.hex_23.Def_Prove2MeCKZRecordDistributions

open Prove2MeCKZRecordDistributions

open scoped BigOperators

theorem Prove2MeCKZRecordDistributions.four_component_distributions (n j : ℕ) (_hn : 0 < n) (_hj : 1 ≤ j) :
    count n .rightMax .reducible (j+1) ≤ count n .rightMax .reducible j ∧
    count n .leftMin .reducible (j+1) ≤ count n .leftMin .reducible j ∧
    count n .leftMax .irreducible (j+1) ≤ count n .leftMax .irreducible j ∧
    count n .rightMin .irreducible (j+1) ≤ count n .rightMin .irreducible j := by sorry
