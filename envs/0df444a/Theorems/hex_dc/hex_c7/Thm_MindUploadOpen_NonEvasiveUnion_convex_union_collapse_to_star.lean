-- Prove2me | Theorems.hex_dc.hex_c7.Thm_MindUploadOpen_NonEvasiveUnion_convex_union_collapse_to_star
-- name    : MindUploadOpen.NonEvasiveUnion.convex_union_collapse_to_star
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T23:04:25.523894+00:00
-- url     : https://prove2.me/theorems/dcc74b44-3f12-5aa1-bb21-610a7920ef39
-- title:
--   Corollary 3.3 — Collapse to the closed star of any face
-- statement:
--   For a convex-union representable simplicial complex K and any face s, K collapses to the closed star of s, that is, the collection of all faces t in K such that t ∪ s is in K.
-- source:
--   R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 ; IMRN 2021(9), 7132-7158, doi:10.1093/imrn/rnz055. Formalization follows arXiv v2. Also Jeffs PhD thesis (2021), Question 7.4.2, https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf . Corollary 3.3, first assertion only. Empty s is allowed. The further collapse to the simplex on nonempty s is not part of this item.

import Definitions.hex_f3.hex_87.Def_MOP_NonEvasiveUnion

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.AlexanderUnion
open MindUploadOpen.NonEvasiveUnion

theorem MindUploadOpen.NonEvasiveUnion.convex_union_collapse_to_star
    (n : ℕ) (K : Code n) (hK : IsSimplicial K)
    (hU : ConvexUnionRepresentable K) (s : Finset (Fin n)) (hs : s ∈ K) :
    Collapses K (closedStar K s) := by
  sorry
