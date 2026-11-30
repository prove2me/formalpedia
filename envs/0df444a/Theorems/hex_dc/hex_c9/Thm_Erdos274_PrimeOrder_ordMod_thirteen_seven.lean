-- Prove2me | Theorems.hex_dc.hex_c9.Thm_Erdos274_PrimeOrder_ordMod_thirteen_seven
-- name    : Erdos274.PrimeOrder.ordMod_thirteen_seven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:04.9128+00:00
-- url     : https://prove2.me/theorems/dcc9d7c0-f491-57c0-aa73-ad3380c8b31f
-- title:
--   Prime Order: ord Mod thirteen seven
-- statement:
--   The Prime Order construction uses the ord Mod thirteen seven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L454-L455
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L454-L455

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

theorem Erdos274.PrimeOrder.ordMod_thirteen_seven : ordMod 13 7 = 12 := by sorry
