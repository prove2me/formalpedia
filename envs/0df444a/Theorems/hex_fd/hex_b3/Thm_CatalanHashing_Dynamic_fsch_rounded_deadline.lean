-- Prove2me | Theorems.hex_fd.hex_b3.Thm_CatalanHashing_Dynamic_fsch_rounded_deadline
-- name    : CatalanHashing.Dynamic.fsch_rounded_deadline
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T17:17:35.850338+00:00
-- url     : https://prove2.me/theorems/fdb3f032-b8a7-5da9-a96a-333eb55b589b
-- title:
--   FSCH rounding and fair-sojourn deadline comparison
-- statement:
--   For fixed hashes in a table with room for all words, the positive query scan for each resident is at most one cell plus its continuous processor-sharing sojourn. The continuous sojourn is expressed as the sum of virtual service interval overlaps. This combines the priority-prefix deadlines in Lemma 7.2 and Theorem 7.3.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, §7 and Appendix B. https://arxiv.org/html/2611.05235v1#S7.SS4

import Definitions.hex_74.hex_70.Def_CatalanHashing_Dynamic_VirtualIntervals

open MeasureTheory
open scoped ENNReal Classical

namespace CatalanHashing.Dynamic

theorem fsch_rounded_deadline (m : ℕ) [NeZero m] {ι : Type*} [Fintype ι]
    (len : ι → ℕ) (hlen : ∀ x, 1 ≤ len x) (hroom : (∑ x, len x) < m)
    (h : ι → unitInterval) (x : ι) :
    (FairSojourn.scanCost m len h (some x) (h x) : ℝ≥0∞) ≤
      1 + FairSojourn.sojourn m len h x := by sorry

end CatalanHashing.Dynamic
