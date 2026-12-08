-- Prove2me | Theorems.hex_f5.hex_71.Thm_Prove2MeCoffeySmith_named_conjecture_false
-- name    : Prove2MeCoffeySmith.named_conjecture_false
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:18.019512+00:00
-- url     : https://prove2.me/theorems/f5719aba-db64-5f52-8211-373925fd4034
-- title:
--   The full named conjecture is false
-- statement:
--   There is a positive ε for which the three named conclusions do not all hold. These are the stated power upper bound and positive lower natural density in each of the positive and negative threshold sets. [Original source](https://rangevoting.org/WarrenSmithPages/homepage/riemann2.pdf#page=5) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/coffey-smith/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/coffey-smith/AUDIT.md)
-- source:
--   Warren D. Smith, February 2005 revision, p. 5, named Coffey–Smith conjecture, https://rangevoting.org/WarrenSmithPages/homepage/riemann2.pdf#page=5

import Definitions.hex_10.hex_e1.Def_Prove2MeCoffeySmith

open Prove2MeCoffeySmith

open scoped BigOperators

theorem Prove2MeCoffeySmith.named_conjecture_false :
    ¬ ∀ ε : ℝ, 0 < ε →
      Upper ε ∧ PositiveFraction (positiveLarge ε) ∧ PositiveFraction (negativeLarge ε) := by sorry
