-- Prove2me | Theorems.hex_ea.hex_cf.Thm_ProductObservables_jordan_associator
-- name    : ProductObservables.jordan_associator
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T18:09:21.487499+00:00
-- url     : https://prove2.me/theorems/eacfc9f0-4a6b-5bdf-8ed7-f7b42bb414de
-- title:
--   Goal — the Jordan product associator
-- statement:
--   The associator of the Jordan product: (A∘B)∘C - A∘(B∘C) = (1/4)[B,[A,C]]. The precise obstruction to associativity of the canonical product of observables, answering why different orderings differ (the mathematical core of problem #012). A provable identity.
-- source:
--   https://assumptionsofphysics.org/problems/012-ProductOfObservables

import Mathlib
import Definitions.hex_c3.hex_23.Def_ProductObservables_Defs

namespace ProductObservables
variable {n : Type} [Fintype n] [DecidableEq n]
theorem jordan_associator (A B C : Matrix n n ℂ) :
    jordanProduct (jordanProduct A B) C - jordanProduct A (jordanProduct B C) =
      (1 / 4 : ℂ) • commutator B (commutator A C) := by sorry
end ProductObservables
