-- Prove2me | Theorems.hex_fc.hex_d5.Thm_MindUploadOpen_LocalMinor_perfect_implies_great
-- name    : MindUploadOpen.LocalMinor.perfect_implies_great
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:39:41.894328+00:00
-- url     : https://prove2.me/theorems/fcd5375b-1575-5b7c-9bcd-2896bf3f58cd
-- title:
--   Remark 9.3 — From locally perfect to locally great
-- statement:
--   If a finite neural code containing the empty set is locally perfect, then it is locally great.
-- source:
--   R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 ; IMRN 2021(9), 7132-7158, doi:10.1093/imrn/rnz055. Remark 9.3, the implication involving local obstructions of the second kind; also the paragraph after thesis Definition 6.8.1. Convex union representability implies collapsibility.

import Definitions.hex_c8.hex_b0.Def_MOP_LocalMinor

noncomputable section
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift MindUploadOpen.ConvexUnionGap
open MindUploadOpen.AlexanderUnion MindUploadOpen.LocalMinor

theorem MindUploadOpen.LocalMinor.perfect_implies_great
    (n : ℕ) (C : Code n) (hzero : ∅ ∈ C)
    (hperfect : LocallyPerfect C) :
    LocallyGreat C := by
  sorry
