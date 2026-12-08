-- Prove2me | Theorems.hex_ff.hex_a5.Thm_Prove2MeShiftedProducts_full_exponent_range
-- name    : Prove2MeShiftedProducts.full_exponent_range
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:39:29.646172+00:00
-- url     : https://prove2.me/theorems/ffa5a78d-f2d0-59b4-b186-b9478803bedc
-- title:
--   Every exponent pair in the conjecture
-- statement:
--   For every pair k,l ≥ 2, every finite modification within the positive integers of the set of xᵏyˡ+1 for positive integers x,y is indecomposable as a product of two positive integer sets with at least two distinct elements each. [Original source](https://www.impan.pl/shop/en/publication/transaction/download/product/112684) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/hajdu-sarkozy-shifted-products/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/hajdu-sarkozy-shifted-products/LEAN_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/HajduSarkozyProducts.lean)
-- source:
--   Hajdu and Sárközy, On multiplicative decompositions of polynomial sequences II, Conjecture 1 and Problem 2′, https://www.impan.pl/shop/en/publication/transaction/download/product/112684

import Definitions.hex_47.hex_f4.Def_Prove2MeShiftedProducts

open Prove2MeShiftedProducts

open scoped BigOperators

theorem Prove2MeShiftedProducts.full_exponent_range (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    TotallyPrimitive (shiftedProducts k l) := by sorry
