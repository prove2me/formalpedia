-- Prove2me | Theorems.hex_e6.hex_d3.Thm_MindUploadOpen_SimplicialLift_minor_preserves_realizability
-- name    : MindUploadOpen.SimplicialLift.minor_preserves_realizability
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:39:18.60679+00:00
-- url     : https://prove2.me/theorems/e6d3f0bc-14ea-557f-9c9c-17846696b00c
-- title:
--   Known realizability and intersection-completeness preserved by minors
-- statement:
--   If C and D are codes on positive numbers of labels, both containing the empty word, and C is a minor of D, then open convex realizability in dimension d, closed convex realizability in dimension d, and intersection-completeness each pass from D to C. Dimension d=0 is included.
-- source:
--   R. Amzi Jeffs, Embedding Dimension Phenomena in Intersection Complete Codes, arXiv:1909.13406v2 (2021-11-16), https://arxiv.org/pdf/1909.13406v2 . Theorem 9.3, first, second, and fourth bullets. Non-degenerate realizations (third bullet) are outside this item.

import Definitions.hex_bd.hex_83.Def_MOP_SimplicialLift

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift

theorem MindUploadOpen.SimplicialLift.minor_preserves_realizability
    (n m d : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (C : Code n) (D : Code m) (hC : ∅ ∈ C) (hD : ∅ ∈ D)
    (hminor : IsMinor C D) :
    (OpenConvexIn m d D → OpenConvexIn n d C) ∧
    (ClosedConvexIn m d D → ClosedConvexIn n d C) ∧
    (IntersectionComplete D → IntersectionComplete C) := by sorry
