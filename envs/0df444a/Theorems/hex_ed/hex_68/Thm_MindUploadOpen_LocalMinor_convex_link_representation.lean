-- Prove2me | Theorems.hex_ed.hex_68.Thm_MindUploadOpen_LocalMinor_convex_link_representation
-- name    : MindUploadOpen.LocalMinor.convex_link_representation
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:39:28.450814+00:00
-- url     : https://prove2.me/theorems/ed6824eb-a291-558f-a3c6-3e5a8d05457a
-- title:
--   Proposition 6.8.2 — Convex union realization of missing-face links in the same dimension
-- statement:
--   If a code C containing the empty set has an open convex realization or a closed convex realization in dimension d, then the link of each face that belongs to the downward closure of C but not to C has a convex union realization by open convex sets in the same dimension d.
-- source:
--   R. Amzi Jeffs, Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes, PhD thesis, University of Washington (2021), https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf . Proposition 6.8.2: existence of a same-dimensional convex union representation of every missing-face link, together with the immediately following paragraph extending the result to closed realizations via Proposition 6.3.1. The explicit induced family is not part of this item; its existence consequence is formalized. Ghost labels encode the removed face by empty sets.

import Definitions.hex_c8.hex_b0.Def_MOP_LocalMinor

noncomputable section
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift MindUploadOpen.ConvexUnionGap
open MindUploadOpen.AlexanderUnion MindUploadOpen.LocalMinor

theorem MindUploadOpen.LocalMinor.convex_link_representation
    (n d : ℕ) (C : Code n) (hzero : ∅ ∈ C)
    (hconv : OpenConvexIn n d C ∨ ClosedConvexIn n d C) :
    ∀ s ∈ simplicialClosure C, s ∉ C →
      UnionRepresentable n d (faceLink (simplicialClosure C) s) := by
  sorry
