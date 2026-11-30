-- Prove2me | Theorems.hex_e3.hex_a6.Thm_Erdos274_divisorMass_mul_singleton
-- name    : Erdos274.divisorMass_mul_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:33.047948+00:00
-- url     : https://prove2.me/theorems/e3a68cb4-b304-4691-a6fd-a48685177d95
-- title:
--   Erdos274: divisor Mass mul singleton
-- statement:
--   The scaling identity for a singleton family.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L58-L59
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L58-L59

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.divisorMass_mul_singleton (k m : ℕ) :
    divisorMass {k * m} = k * divisorMass {m} := by sorry
