-- Prove2me | Theorems.hex_e4.hex_54.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_nineteen
-- name    : Erdos274.PrimeOrder.ordMod_thirtyone_nineteen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:56.222719+00:00
-- url     : https://prove2.me/theorems/e454078d-047a-4822-a888-cd39d80b2f31
-- title:
--   Prime Order: ord Mod thirtyone nineteen
-- statement:
--   The Prime Order construction uses the ord Mod thirtyone nineteen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L666-L667
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L666-L667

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

theorem Erdos274.PrimeOrder.ordMod_thirtyone_nineteen : ordMod 31 19 = 15 := by sorry
