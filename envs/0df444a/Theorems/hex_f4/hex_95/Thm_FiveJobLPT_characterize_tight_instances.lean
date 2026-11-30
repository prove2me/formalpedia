-- Prove2me | Theorems.hex_f4.hex_95.Thm_FiveJobLPT_characterize_tight_instances
-- name    : FiveJobLPT.characterize_tight_instances
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:14:40.075129+00:00
-- url     : https://prove2.me/theorems/f4954832-aa29-5e88-9226-335d339cb61b
-- title:
--   Equality cases for five-job two-machine longest-processing-time scheduling
-- statement:
--   Take five strictly positive real job lengths and two identical machines. Sort the jobs in nonincreasing order and assign each job to a currently less-loaded machine, breaking ties toward the first machine. Let C be the resulting makespan and OPT the minimum makespan over all assignments. Then C/OPT = 7/6 if and only if the multiset of job lengths is a positive multiple of (3,3,2,2,2). The formal statement compares 6C with 7OPT without division and uses sorted inputs to represent the multiset. This is a scheduling result for a finite auxiliary model, not a circuit-complexity claim.
-- source:
--   P03 candidate event P03:323; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_2d.hex_d5.Def_T69P03FiveJobLPT

theorem FiveJobLPT.characterize_tight_instances (w : FiveJobLPT.Jobs) (hw : FiveJobLPT.PositiveAndSorted w) (opt : ℝ) (hopt : FiveJobLPT.IsOptimal w opt) : 6 * FiveJobLPT.greedyMakespan w = 7 * opt ↔ FiveJobLPT.ScaledTightInstance w := by sorry
