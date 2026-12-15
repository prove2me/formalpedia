-- Prove2me | Theorems.hex_ea.hex_41.Thm_Prove2MeNumericalSemigroupLeafType_infinite_counterfamily
-- name    : Prove2MeNumericalSemigroupLeafType.infinite_counterfamily
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:14.555506+00:00
-- url     : https://prove2.me/theorems/ea41a132-ac10-5918-ab23-50c68b91bf64
-- title:
--   Uniform infinite counterexample family with exact genus and type
-- statement:
--   For every natural s≥5, some leaf numerical semigroup has genus 3s²−2s+1 and type 2s²−4s+3, exceeding the ceiling of Conjecture 4.4 at that genus. [Original source](https://arxiv.org/html/2507.15006v2#S4.Thmconjecture4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chappelon-ramirez-stamate-leaf-type/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chappelon-ramirez-stamate-leaf-type/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/ChappelonRamirezStamateLeafType.lean)
-- source:
--   Chappelon, Ramírez Alfonsín and Stamate, Numerical semigroup tree: type-representation, Conjecture 4.4, https://arxiv.org/html/2507.15006v2#S4.Thmconjecture4

import Definitions.hex_11.hex_01.Def_Prove2MeNumericalSemigroupLeafType

open Prove2MeNumericalSemigroupLeafType

open scoped BigOperators

theorem Prove2MeNumericalSemigroupLeafType.infinite_counterfamily (s : ℕ) (hs : 5 ≤ s) :
    ∃ S : Set ℕ, NumericalSemigroup S ∧ Leaf S ∧
      genus S = 3*s^2-2*s+1 ∧ semigroupType S = 2*s^2-4*s+3 ∧
      proposedBound (genus S) < semigroupType S := by sorry
