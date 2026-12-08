-- Prove2me | Theorems.hex_f8.hex_16.Thm_Prove2MeLiChromaticCoefficient_literal_tree_and_coefficients
-- name    : Prove2MeLiChromaticCoefficient.literal_tree_and_coefficients
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:49:31.460586+00:00
-- url     : https://prove2.me/theorems/f816f510-71ec-57dd-90ff-972c2bf1bc94
-- title:
--   The actual 31-vertex tree and its two elementary coefficients
-- statement:
--   The exhibited graph is a tree with unique degree-four vertex 0, exactly one leaf neighbor at that vertex, and at least two vertices of degree above two. It realizes every integer partition of 31 as a connected block-size multiset. There are eight of triple-plus-pairs type, whose elementary coefficient is 29, and the coefficient at eight pairs and five triples is −6304. [Original source](https://arxiv.org/abs/2503.09484v2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/li-coefficient-sign/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/li-coefficient-sign/NOVELTY.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/li-coefficient-sign/LEAN.md)
-- source:
--   Ethan Y. H. Li, Problems 4.6 first question and 4.9, https://arxiv.org/abs/2503.09484v2

import Definitions.hex_e5.hex_69.Def_Prove2MeLiChromaticCoefficient

open Prove2MeLiChromaticCoefficient

open scoped BigOperators

theorem Prove2MeLiChromaticCoefficient.literal_tree_and_coefficients :
    witness.IsTree ∧ degree 0=4 ∧ degree 8=3 ∧
    (∀ v : Fin 31, v ≠ 0 → degree v < 4) ∧
    Set.ncard {u : Fin 31 | witness.Adj 0 u ∧ degree u=1}=1 ∧
    (∀ shape : Multiset ℕ, shape.sum=31 → (∀ k ∈ shape, 0 < k) → ∃ P, ConnectedPartition P ∧ sizes P=shape) ∧
    Set.ncard {P | ConnectedPartition P ∧ sizes P=triplePairs}=8 ∧
    ∃ c : Multiset ℕ →₀ ℤ, Expansion c ∧ c triplePairs=29 ∧ c eightPairsFiveTriples = -6304 := by sorry
