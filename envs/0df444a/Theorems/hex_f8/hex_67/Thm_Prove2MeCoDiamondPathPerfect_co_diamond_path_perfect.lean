-- Prove2me | Theorems.hex_f8.hex_67.Thm_Prove2MeCoDiamondPathPerfect_co_diamond_path_perfect
-- name    : Prove2MeCoDiamondPathPerfect.co_diamond_path_perfect
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:13.196132+00:00
-- url     : https://prove2.me/theorems/f8674411-0dfc-50a7-b4de-7090b9eab5c6
-- title:
--   Exact co-diamond-free path-perfect assertion
-- statement:
--   Every finite graph without an induced copy of one edge and two isolated vertices has the following property for each induced subgraph. The supremum over simple paths of the chromatic number induced on their vertices is the whole subgraph chromatic number. [Original source](https://arxiv.org/html/2506.19100v1#S7) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cameron-clow-co-diamond-path-perfect/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cameron-clow-co-diamond-path-perfect/REVIEW.md)
-- source:
--   Cameron and Clow, arXiv:2506.19100v1, Conjecture 7.3 and §1.2, https://arxiv.org/html/2506.19100v1#S7

import Definitions.hex_c9.hex_56.Def_Prove2MeCoDiamondPathPerfect

open Prove2MeCoDiamondPathPerfect

open scoped BigOperators

theorem Prove2MeCoDiamondPathPerfect.co_diamond_path_perfect {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : ¬ Induces G coDiamond) :
    ∀ S : Set V, pathSpan (G.induce S) = (G.induce S).chromaticNumber := by sorry
