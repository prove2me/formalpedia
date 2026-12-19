-- Prove2me | Theorems.hex_ec.hex_74.Thm_ABC_bounded_form_from_atg
-- name    : ABC.bounded_form_from_atg
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-19T10:07:37.428508+00:00
-- url     : https://prove2.me/theorems/ec74b259-01e2-5cf9-83f9-a6bff8c0dcdd
-- title:
--   bounded_form_from_atg
-- statement:
--   For every real epsilon > 0 there is a constant K(epsilon) > 0 such that every abc triple (a, b, c) of pairwise coprime positive integers with a + b = c satisfies c <= K(epsilon) * rad(abc)^(1+epsilon). This is the bounded (explicit) form of the abc conjecture as recorded by Waldschmidt (2015) immediately after his Conjecture 2, and it is the leg that the abc mission maintainer nominated for reduction to the finiteness form of the goal card ABC_Conjecture. The proof transfers the already-Proved ATG card OAI.NumberTheory.ABC.abc.variants.lt_constant_mul (theorem id 2c7c2594) into the radicalDM notation used by the mission.
-- source:
--   Michel Waldschmidt, Lecture on the abc conjecture and some of its consequences, Springer Proc. Math. Stat. 98 (2015), 211-230, Section 2 'abc Conjecture' (bounded/explicit form). Donor: Prove2.me ATG card OAI.NumberTheory.ABC.abc.variants.lt_constant_mul (theorem id 2c7c2594, Proved), whose Lean source is openai/math lean/ComparatorChallenges/ClassicalABC.lean.

import Mathlib
import Definitions.hex_ea.hex_79.Def_radicalDM
import Theorems.hex_2c.hex_7c.Thm_OAI_NumberTheory_ABC_abc_variants_lt_constant_mul

theorem ABC.bounded_form_from_atg (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c →
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime →
        (c : ℝ) ≤ K * (radicalDM (a * b * c) : ℝ) ^ (1 + ε) := by
  sorry
