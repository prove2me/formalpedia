-- Prove2me | Theorems.hex_e3.hex_59.Thm_Prove2MeCircularUpperHalfThreeResidue_three_block_family
-- name    : Prove2MeCircularUpperHalfThreeResidue.three_block_family
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:06.803597+00:00
-- url     : https://prove2.me/theorems/e3598f97-e33e-555e-b55b-a5adc78bc395
-- title:
--   All parameters g≥6 give Δ+2/3 at degree Δ=4g+3
-- statement:
--   For every g≥6 there exists a simple graph on 6g+1 vertices with maximum degree 4g+3 and circular chromatic index exactly 4g+3+2/3. [Original source](https://arxiv.org/html/2603.08822v1#S8) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/circular-index-upper-half-delta-3-mod-4/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/circular-index-upper-half-delta-3-mod-4/FORMALIZATION.md)
-- source:
--   Mazák and Zrubák, Section 8, remark after Problem 7, https://arxiv.org/html/2603.08822v1#S8

import Definitions.hex_0c.hex_c5.Def_Prove2MeCircularUpperHalfThreeResidue

open Prove2MeCircularUpperHalfThreeResidue

open scoped BigOperators

theorem Prove2MeCircularUpperHalfThreeResidue.three_block_family (g : ℕ) (hg : 6 ≤ g) :
    ExistsWithIndex (6*g+1) (4*g+3) (4*(g : ℝ)+3+2/3) := by sorry
