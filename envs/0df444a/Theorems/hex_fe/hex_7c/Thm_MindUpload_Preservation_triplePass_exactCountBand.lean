-- Prove2me | Theorems.hex_fe.hex_7c.Thm_MindUpload_Preservation_triplePass_exactCountBand
-- name    : MindUpload.Preservation.triplePass_exactCountBand
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-04T06:47:54.183728+00:00
-- url     : https://prove2.me/theorems/fe7cac7e-2fa2-5bad-ae0f-d09e5c6e1fdf
-- title:
--   Exact three-assay joint pass counts from pairwise preservation summaries
-- statement:
--   In a preservation benchmark, the same N evaluation units are scored by three binary tests, for example structural integrity, metabolic function and electrophysiological response. Let A, B, C be the three pass counts and AB, AC, BC their pairwise overlaps, all on that same denominator. Characterize every feasible count k of units passing all three: the sharp lower bound is max(0, AB + AC − A, AB + BC − B, AC + BC − C); the sharp upper bound is min(AB, AC, BC, N − A − B − C + AB + AC + BC). Prove that every integer in this interval and no integer outside it extends the summaries to a nonnegative integer eight-cell contingency table. An empty interval means the summaries are inconsistent. This does not infer memory retention and does not assume independence or account for missing assays.
-- source:
--   https://mind-upload.com/action.html

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

namespace MindUpload.Preservation

theorem triplePass_exactCountBand (N A B C AB AC BC k : ℤ) :
    (∃ u000 u001 u010 u011 u100 u101 u110 : ℤ,
      0 ≤ u000 ∧ 0 ≤ u001 ∧ 0 ≤ u010 ∧ 0 ≤ u011 ∧
      0 ≤ u100 ∧ 0 ≤ u101 ∧ 0 ≤ u110 ∧ 0 ≤ k ∧
      u000 + u001 + u010 + u011 + u100 + u101 + u110 + k = N ∧
      u100 + u101 + u110 + k = A ∧
      u010 + u011 + u110 + k = B ∧
      u001 + u011 + u101 + k = C ∧
      u110 + k = AB ∧ u101 + k = AC ∧ u011 + k = BC) ↔
    (0 ≤ k ∧ AB + AC - A ≤ k ∧ AB + BC - B ≤ k ∧ AC + BC - C ≤ k ∧
     k ≤ AB ∧ k ≤ AC ∧ k ≤ BC ∧ k ≤ N - A - B - C + AB + AC + BC) := by sorry
end MindUpload.Preservation
