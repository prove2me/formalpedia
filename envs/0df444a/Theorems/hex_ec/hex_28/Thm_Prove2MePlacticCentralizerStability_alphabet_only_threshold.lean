-- Prove2me | Theorems.hex_ec.hex_28.Thm_Prove2MePlacticCentralizerStability_alphabet_only_threshold
-- name    : Prove2MePlacticCentralizerStability.alphabet_only_threshold
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:39:31.375274+00:00
-- url     : https://prove2.me/theorems/ec287e16-77f6-504f-8bc4-587288be2af0
-- title:
--   Every centralizer is fixed beyond the explicit cutoff
-- statement:
--   Given a finite word u on positive integers with largest letter m, take any k,l≥m(m+1)/2+2. Every positive-integer word commutes with uᵏ in the plactic monoid if and only if it commutes with uˡ. The empty word uses m=0. [Original source](https://arxiv.org/abs/2410.20460) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/sagan-wilson-plactic/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/sagan-wilson-plactic/AUDIT.md)
-- source:
--   Sagan and Wilson, Centralizers in the plactic monoid, Conjecture 7.2, https://arxiv.org/abs/2410.20460

import Definitions.hex_f4.hex_c5.Def_Prove2MePlacticCentralizerStability

open Prove2MePlacticCentralizerStability

open scoped BigOperators

theorem Prove2MePlacticCentralizerStability.alphabet_only_threshold (u v : List ℕ) (hu : ∀ a ∈ u, 0 < a) (hv : ∀ a ∈ v, 0 < a)
    (k l : ℕ) (hk : cutoff u ≤ k) (hl : cutoff u ≤ l) :
    Commutes v (power u k) ↔ Commutes v (power u l) := by sorry
