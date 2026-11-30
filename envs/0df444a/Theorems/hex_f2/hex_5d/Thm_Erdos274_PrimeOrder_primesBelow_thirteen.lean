-- Prove2me | Theorems.hex_f2.hex_5d.Thm_Erdos274_PrimeOrder_primesBelow_thirteen
-- name    : Erdos274.PrimeOrder.primesBelow_thirteen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:13.138057+00:00
-- url     : https://prove2.me/theorems/f25d346b-927c-4d04-bf25-f168e4a10211
-- title:
--   Prime Order: primes Below thirteen
-- statement:
--   The Prime Order construction uses the primes Below thirteen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L443-L443
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L443-L443

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset

theorem Erdos274.PrimeOrder.primesBelow_thirteen : Nat.primesBelow 13 = {2, 3, 5, 7, 11} := by sorry
