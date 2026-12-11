-- Prove2me | Theorems.hex_f7.hex_95.Thm_Prove2MeSoukupMatchingComponents_matching_components
-- name    : Prove2MeSoukupMatchingComponents.matching_components
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T03:31:50.824401+00:00
-- url     : https://prove2.me/theorems/f79596ba-5d7d-52cc-9b8f-4ba4f1f0ae36
-- title:
--   Matchable pairs are classified by the unordered pair of original components
-- statement:
--   For every bipartite relation R on arbitrary sets, any two matchable same-shore pairs are in the same matching-step auxiliary component if and only if their original endpoint components agree under one of the two bijections of the endpoints. [Original source](https://arxiv.org/html/2610.08027v1#S1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/soukup-complementary-graph-product/COMPONENTS.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/soukup-complementary-graph-product/REVIEW.md)
-- source:
--   Soukup, Problem 1.4, ZFC matching-component lemma, https://arxiv.org/html/2610.08027v1#S1

import Definitions.hex_3d.hex_4d.Def_Prove2MeSoukupMatchingComponents

open Prove2MeSoukupMatchingComponents

open scoped BigOperators

theorem Prove2MeSoukupMatchingComponents.matching_components {L U : Type*} (R : L → U → Prop) (a b : SameShore L U)
    (ha : Matchable R a) (hb : Matchable R b) :
    Relation.ReflTransGen (Step R) a b ↔ SameLabels R a b := by sorry
