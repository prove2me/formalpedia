-- Prove2me | Theorems.hex_fe.hex_6d.Thm_MindUploadOpen_OrientedCovectors_missing_links_contractible
-- name    : MindUploadOpen.OrientedCovectors.missing_links_contractible
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:55:39.32318+00:00
-- url     : https://prove2.me/theorems/fe6d6233-7aa9-5a5b-ba97-448c6ed1aa4f
-- title:
--   Known result 3.3: links of missing faces of a covector activity code are contractible
-- statement:
--   For any finite family of sign vectors satisfying the four covector axioms, the geometric realization of the link of each face that lies in the subset closure of the positive activity code but is not a codeword is contractible.
-- source:
--   Alexander Kunin, Caitlin Lienkaemper, and Zvi Rosen, Oriented Matroids and Combinatorial Neural Codes, arXiv:2002.03542v2 (10 November 2022), https://arxiv.org/html/2002.03542v2 ; Combinatorial Theory 3(1) (2023), #14, https://doi.org/10.5070/C63160427 . Proposition 3.3, specialized to the positive covector code itself, and its proof. This is contractibility, not collapsibility; the full assertion about all code minors is not asserted here.

import Definitions.hex_fa.hex_26.Def_MOP_OrientedCovectors

open MindUploadOpen.ConvexCodes
open MindUploadOpen.LocalMinor
open MindUploadOpen.ShellableBalls
open MindUploadOpen.OrientedCovectors

theorem MindUploadOpen.OrientedCovectors.missing_links_contractible
    (n : ℕ) (L : Set (Fin n → SignType)) (hL : CovectorAxioms L) :
    ∀ s ∈ simplicialClosure (positiveCode L), s ∉ positiveCode L →
      ContractibleSpace ↥(realization (faceLink (simplicialClosure (positiveCode L)) s)) := by
  sorry
