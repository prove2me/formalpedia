-- Prove2me | Theorems.hex_f7.hex_b7.Thm_Prove2MeGilmoreWeightedMatchings_weighted_first_column
-- name    : Prove2MeGilmoreWeightedMatchings.weighted_first_column
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:41:00.475341+00:00
-- url     : https://prove2.me/theorems/f7b7eee1-e623-560b-b0d6-f96e08005fee
-- title:
--   First-column identity including alignment weights
-- statement:
--   For every n≥2, the entry in row n and column one of the leading block of the product Bₙ₋₁⋯B₀ at y=1 equals the weighted enumeration of perfect matchings of 2(n−1) ordered points, with a factor r for each crossing, s for each nesting and μ for each alignment. [Original source](https://arxiv.org/abs/2106.00656v2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gilmore-crossing-nesting/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/GilmoreCrossingNesting.lean)
-- source:
--   Gilmore, Trees, forests, and total positivity I, published Conjecture 6.16 and arXiv v2 Conjecture 6.11, https://arxiv.org/abs/2106.00656v2

import Definitions.hex_38.hex_d8.Def_Prove2MeGilmoreWeightedMatchings

open Prove2MeGilmoreWeightedMatchings

open scoped BigOperators

theorem Prove2MeGilmoreWeightedMatchings.weighted_first_column (R : Type) [CommSemiring R] (n : ℕ) (hn : 2 ≤ n) (r s mu : R) :
    firstColumn n hn r s mu = matchingWeight (2*(n-1)) r s mu := by sorry
