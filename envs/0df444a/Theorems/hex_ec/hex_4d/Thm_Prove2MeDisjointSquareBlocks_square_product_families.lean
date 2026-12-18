-- Prove2me | Theorems.hex_ec.hex_4d.Thm_Prove2MeDisjointSquareBlocks_square_product_families
-- name    : Prove2MeDisjointSquareBlocks.square_product_families
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T03:39:27.54019+00:00
-- url     : https://prove2.me/theorems/ec4de00f-df45-5ff1-87d9-7c5ed78d7dea
-- title:
--   Every sufficiently large block count for each fixed length
-- statement:
--   For each natural ℓ≥2 there is a threshold R such that every natural r≥R admits infinitely many distinct collections of exactly r disjoint intervals of positive integers, each of length ℓ, with square product. [Original source](https://www.e-periodica.ch/view/ens-001/2005/51/417) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ulas-disjoint-square-blocks/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ulas-disjoint-square-blocks/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/UlasDisjointSquareBlocks.lean)
-- source:
--   Maciej Ulas, On products of disjoint blocks of consecutive integers, Conjecture 4, p. 333, https://www.e-periodica.ch/view/ens-001/2005/51/417

import Definitions.hex_8e.hex_9b.Def_Prove2MeDisjointSquareBlocks

open Prove2MeDisjointSquareBlocks

open scoped BigOperators

theorem Prove2MeDisjointSquareBlocks.square_product_families (length : ℕ) (hl : 2 ≤ length) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      Set.Infinite {S : Finset ℕ | S.card = r ∧ DisjointBlocks length S ∧
        IsSquare (∏ a ∈ S, blockProduct length a)} := by sorry
