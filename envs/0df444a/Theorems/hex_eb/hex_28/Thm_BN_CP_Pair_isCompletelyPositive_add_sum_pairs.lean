-- Prove2me | Theorems.hex_eb.hex_28.Thm_BN_CP_Pair_isCompletelyPositive_add_sum_pairs
-- name    : BN.CP.Pair.isCompletelyPositive_add_sum_pairs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:59:53.414882+00:00
-- url     : https://prove2.me/theorems/eb28d01e-c750-52db-9362-e730dd1d403b
-- title:
--   Pair: is Completely Positive add sum pairs
-- statement:
--   The Pair construction uses the is Completely Positive add sum pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L306-L335
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L306-L335

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
variable [LinearOrder n]

theorem BN.CP.Pair.isCompletelyPositive_add_sum_pairs {C : Matrix n n ℝ} (hC : IsCompletelyPositive C)
    (ℓ : n → n → ℝ) (s : Finset (n × n)) (hs : s ⊆ offDiagLt)
    (hℓ : ∀ p ∈ s, 0 ≤ ℓ p.1 p.2) (hslack : ∀ p ∈ s, ℓ p.1 p.2 ≤ C p.1 p.2) :
    IsCompletelyPositive
      (C + ∑ p ∈ s, ℓ p.1 p.2 • vecMulVec (e p.1 - e p.2) (e p.1 - e p.2)) := by sorry

alias «BN».«isCompletelyPositive_add_sum_pairs» := BN.CP.Pair.isCompletelyPositive_add_sum_pairs
