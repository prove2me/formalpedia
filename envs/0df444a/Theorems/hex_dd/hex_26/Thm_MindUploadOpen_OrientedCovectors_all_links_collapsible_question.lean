-- Prove2me | Theorems.hex_dd.hex_26.Thm_MindUploadOpen_OrientedCovectors_all_links_collapsible_question
-- name    : MindUploadOpen.OrientedCovectors.all_links_collapsible_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:56:03.516605+00:00
-- url     : https://prove2.me/theorems/dd2662cf-b14f-5005-a008-bc9ea983cde7
-- title:
--   Open problem 6.7: are links of missing faces collapsible for every oriented matroid?
-- statement:
--   The affirmative form of the question: for any finite family of sign vectors satisfying the four covector axioms, the links of all missing faces of the positive activity code are collapsible. Linear realizability is not assumed.
-- source:
--   Alexander Kunin, Caitlin Lienkaemper, and Zvi Rosen, Oriented Matroids and Combinatorial Neural Codes, arXiv:2002.03542v2 (10 November 2022), https://arxiv.org/html/2002.03542v2 ; Combinatorial Theory 3(1) (2023), #14, https://doi.org/10.5070/C63160427 . Question 6.7, first sentence, affirmative branch. The authors pose a question, not an asserted affirmative conjecture. The broader subsequent classification question is outside this target. Existing locally-great terminology means every missing-face link is collapsible.

import Definitions.hex_fa.hex_26.Def_MOP_OrientedCovectors

open MindUploadOpen.ConvexCodes
open MindUploadOpen.LocalMinor
open MindUploadOpen.ShellableBalls
open MindUploadOpen.OrientedCovectors

theorem MindUploadOpen.OrientedCovectors.all_links_collapsible_question
    (n : ℕ) (L : Set (Fin n → SignType)) (hL : CovectorAxioms L) :
    LocallyGreat (positiveCode L) := by
  sorry
