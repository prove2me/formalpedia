-- Prove2me | Theorems.hex_e0.hex_c9.Thm_BalanceSpecification_FiveSymbol_mixing_bridges
-- name    : BalanceSpecification.FiveSymbol.mixing_bridges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:11:10.782536+00:00
-- url     : https://prove2.me/theorems/e0c993c0-b487-4661-9286-981474a669b4
-- title:
--   Five Symbol: mixing bridges
-- statement:
--   The explicit bridge construction gives every sufficiently large bridge length.
--
--   Source: https://github.com/pseudorandom/balance_and_specification/blob/62771ced95e6f431064d40780b623362263ae9e4/BalanceSpecificaton/FiveSymbol.lean#L563-L571
-- source:
--   https://github.com/pseudorandom/balance_and_specification/blob/62771ced95e6f431064d40780b623362263ae9e4/BalanceSpecificaton/FiveSymbol.lean#L563-L571

module
public import Definitions.hex_02.hex_34.Def_BalanceSpecificaton_Shortlex
public import Definitions.hex_cb.hex_6f.Def_BalanceSpecificaton_Forbidden
public import Definitions.hex_e5.hex_39.Def_BalanceSpecificaton_Synchronization
public import Mathlib.Tactic
public import Definitions.hex_11.hex_8e.Def_BalanceSpecificaton_FiveSymbol
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification BalanceSpecification.FiveSymbol

theorem BalanceSpecification.FiveSymbol.mixing_bridges : ∀ u ∈ language shift, ∀ v ∈ language shift,
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ b ∈ language shift, b.length = n ∧ u ++ b ++ v ∈ language shift := by sorry
