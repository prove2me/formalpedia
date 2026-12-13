-- Prove2me | Theorems.hex_f8.hex_3a.Thm_MindUploadOpen_NonEvasiveUnion_non_evasiveness_question
-- name    : MindUploadOpen.NonEvasiveUnion.non_evasiveness_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T23:04:39.669621+00:00
-- url     : https://prove2.me/theorems/f83ac88e-207f-5c9b-bead-7915cc867193
-- title:
--   Is the intersection structure of convex-union representable receptive fields non-evasive?
-- statement:
--   This is the affirmative proposition asking whether, for n ≥ 1, a simplicial complex K on finitely many labels that is realized as the nerve of open convex sets in some finite dimension whose union is also convex is non-evasive on the full label set.
-- source:
--   R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 ; IMRN 2021(9), 7132-7158, doi:10.1093/imrn/rnz055. Formalization follows arXiv v2. Also Jeffs PhD thesis (2021), Question 7.4.2, https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf . Question 10.2, positive formulation of the open question; also thesis Question 7.4.2. Non-evasiveness uses the explicit recursive definition in Aransay-Lamban-Rubio Definition 2.6, not ordered non-evasiveness.

import Definitions.hex_f3.hex_87.Def_MOP_NonEvasiveUnion

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.AlexanderUnion
open MindUploadOpen.NonEvasiveUnion

theorem MindUploadOpen.NonEvasiveUnion.non_evasiveness_question
    (n : ℕ) (hn : 1 ≤ n) (K : Code n) (hK : IsSimplicial K)
    (hU : ConvexUnionRepresentable K) :
    NonEvasive (Finset.univ : Finset (Fin n)) K := by
  sorry
