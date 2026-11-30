-- Prove2me | Theorems.hex_e7.hex_19.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_three
-- name    : Erdos274.PrimeOrder.ordMod_thirtyone_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:54.99179+00:00
-- url     : https://prove2.me/theorems/e719e65a-b214-40a7-b467-183395628eaf
-- title:
--   Prime Order: ord Mod thirtyone three
-- statement:
--   The Prime Order construction uses the ord Mod thirtyone three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L648-L649
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L648-L649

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

theorem Erdos274.PrimeOrder.ordMod_thirtyone_three : ordMod 31 3 = 30 := by sorry
