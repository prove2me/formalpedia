-- Prove2me | Theorems.hex_f9.hex_31.Thm_Erdos274_sum_le_mertensProd_mul_divisorMass
-- name    : Erdos274.sum_le_mertensProd_mul_divisorMass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:17.033907+00:00
-- url     : https://prove2.me/theorems/f93142f4-0dd0-4c5a-8e9e-ff5039a3259a
-- title:
--   Erdos274: sum le mertens Prod mul divisor Mass
-- statement:
--   **Lemma E.**  If every `s ∈ R` is positive with prime factors in `Q`, then
--   `Σ_{s ∈ R} s ≤ M(Q) · μ(D(R))`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/Efficiency.lean#L123-L137
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/Efficiency.lean#L123-L137

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.sum_le_mertensProd_mul_divisorMass {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {R : Finset ℕ} (hR : ∀ s ∈ R, 0 < s ∧ s.primeFactors ⊆ Q) :
    ∑ s ∈ R, (s : ℚ) ≤ mertensProd Q * divisorMass R := by sorry
