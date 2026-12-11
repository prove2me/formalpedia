-- Prove2me | Theorems.hex_fa.hex_6c.Thm_MindUploadOpen_SimplicialLift_same_dimension_simplicial_lift_question
-- name    : MindUploadOpen.SimplicialLift.same_dimension_simplicial_lift_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:39:39.291041+00:00
-- url     : https://prove2.me/theorems/fa6c918a-14cf-5693-a186-dcea98be32df
-- title:
--   Does a simplicial complex preserving the minimum open dimension exist?
-- statement:
--   This is the affirmative statement of the question whether, for an intersection-complete code C containing the empty word, there exists a simplicial complex D having C as a minor such that the minimum open embedding dimensions of C and D coincide.
-- source:
--   R. Amzi Jeffs, Embedding Dimension Phenomena in Intersection Complete Codes, arXiv:1909.13406v2 (2021-11-16), https://arxiv.org/pdf/1909.13406v2 . Question 10.4 (positive formulation of an open question, not an asserted positive conjecture). Both finite minimal dimensions and the surjective morphism from D to C are required. Finiteness for intersection complete codes is known from Theorem 1.5.

import Definitions.hex_bd.hex_83.Def_MOP_SimplicialLift

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift

theorem MindUploadOpen.SimplicialLift.same_dimension_simplicial_lift_question
    (n : ℕ) (hn : 1 ≤ n) (C : Code n) (hC : ∅ ∈ C)
    (hintersection : IntersectionComplete C) :
    ∃ (m d : ℕ) (D : Code m),
      1 ≤ m ∧ ∅ ∈ D ∧ IsSimplicial D ∧ IsMinor C D ∧
      OpenDimExactly n d C ∧ OpenDimExactly m d D := by sorry
