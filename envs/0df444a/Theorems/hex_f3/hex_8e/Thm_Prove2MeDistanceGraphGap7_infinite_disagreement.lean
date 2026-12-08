-- Prove2me | Theorems.hex_f3.hex_8e.Thm_Prove2MeDistanceGraphGap7_infinite_disagreement
-- name    : Prove2MeDistanceGraphGap7.infinite_disagreement
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:27:15.831649+00:00
-- url     : https://prove2.me/theorems/f38e7f3f-346e-5975-8ff6-654785e43763
-- title:
--   The strictly discrepant residue subclass
-- statement:
--   For each k≥50 congruent to five modulo nine, the original predicted density exceeds the exact value by (k−41)/(9(k+1)(k+8)). [Original source](https://arxiv.org/pdf/1401.7183#page=34) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/distance-graph-densities/CLASSIFICATION.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/distance-graph-densities/LEAN.md)
-- source:
--   Carraher, Galvin, Hartke, Radcliffe and Stolee, Conjecture 39 in the arXiv preprint, https://arxiv.org/pdf/1401.7183#page=34

import Definitions.hex_8e.hex_dd.Def_Prove2MeDistanceGraphGap7

open Prove2MeDistanceGraphGap7

open scoped BigOperators

theorem Prove2MeDistanceGraphGap7.infinite_disagreement (k : ℕ) (_hk : 50 ≤ k) (_hr : k % 9 = 5) :
    (4*(k : ℝ)-2)/(9*((k : ℝ)+1)) - packing k 7 =
      ((k : ℝ)-41)/(9*((k : ℝ)+1)*((k : ℝ)+8)) := by sorry
