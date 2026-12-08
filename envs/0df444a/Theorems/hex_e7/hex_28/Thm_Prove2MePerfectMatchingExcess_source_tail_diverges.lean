-- Prove2me | Theorems.hex_e7.hex_28.Thm_Prove2MePerfectMatchingExcess_source_tail_diverges
-- name    : Prove2MePerfectMatchingExcess.source_tail_diverges
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:41:15.585109+00:00
-- url     : https://prove2.me/theorems/e728b3c5-7c69-57ea-ba65-4dfa926975c4
-- title:
--   Eventual max counts, quantitative excess, and tail-minimum divergence
-- statement:
--   There is a sequence of integer excesses cₚ whose values give the eventual exact extremal edge count n²+cₚ for graphs on 2n vertices with p>0 perfect matchings. For p≥2 the excess is at least (√(8(1+⌊log₂(p−1)⌋)+1)−3)/4, and the attained minima over all q≥p tend to positive infinity. [Original source](https://dwest.web.illinois.edu/pubs/perfmat.pdf#page=21) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/hartke-stolee-west-yancey-matching-excess/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/hartke-stolee-west-yancey-matching-excess/STATEMENT_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/HartkeMatchingExcess.lean)
-- source:
--   Hartke, Stolee, West and Yancey, Extremal Graphs with a Given Number of Perfect Matchings, Conjecture 9.15, https://dwest.web.illinois.edu/pubs/perfmat.pdf#page=21

import Definitions.hex_f5.hex_42.Def_Prove2MePerfectMatchingExcess

open Prove2MePerfectMatchingExcess

open scoped BigOperators

theorem Prove2MePerfectMatchingExcess.source_tail_diverges :
    ∃ c : ℕ → ℤ,
      (∀ p : ℕ, 0 < p → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (extremalEdges n p : ℤ) = (n : ℤ)^2 + c p) ∧
      (∀ p : ℕ, 2 ≤ p → lowerBound p ≤ (c p : ℝ)) ∧
      (∀ p : ℕ, 0 < p → ∃ q : ℕ, p ≤ q ∧ c q = tailMin c p) ∧
      Filter.Tendsto (tailMin c) Filter.atTop Filter.atTop := by sorry
