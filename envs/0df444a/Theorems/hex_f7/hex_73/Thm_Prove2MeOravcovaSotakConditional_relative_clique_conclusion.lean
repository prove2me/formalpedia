-- Prove2me | Theorems.hex_f7.hex_73.Thm_Prove2MeOravcovaSotakConditional_relative_clique_conclusion
-- name    : Prove2MeOravcovaSotakConditional.relative_clique_conclusion
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:33.810864+00:00
-- url     : https://prove2.me/theorems/f773086a-9aad-5e3c-a321-98d1a7adf1bd
-- title:
--   The original conclusion on the four sizes
-- statement:
--   Under the same hypotheses, a primitive k-distance set with chromatic number k+1 is the exceptional five-element set, an instance of the Oravcová–Soták family, or contains a k-clique in the integer distance graph. [Original source](https://arxiv.org/abs/2401.12347) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/oravcova-sotak/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/OravcovaSotakClassification.lean)
-- source:
--   Oravcová and Soták, On a problem concerning integer distance graphs, Conjecture 2.7, https://arxiv.org/abs/2401.12347

import Definitions.hex_10.hex_52.Def_Prove2MeOravcovaSotakConditional

open Prove2MeOravcovaSotakConditional

open scoped BigOperators

theorem Prove2MeOravcovaSotakConditional.relative_clique_conclusion (_h5 : R5) (_h6 : R6) (_h7 : R7) (_h8 : R8)
    (k : ℕ) (_hk : k ∈ [5,6,7,8]) (D : List ℕ) (_hD : Primitive k D)
    (_hχ : (graph D).chromaticNumber = (k : ℕ∞)+1) :
    D.Perm [1,4,5,6,7] ∨
      (∃ m : ℕ, 0 < m ∧ D.Perm (4*m :: (2*m+1) :: List.range' 1 (2*m-1))) ∨
        ∃ S : Finset ℤ, (graph D).IsNClique k S := by sorry
