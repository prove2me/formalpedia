-- Prove2me | Theorems.hex_f8.hex_11.Thm_Erdos274_PrimeOrder_ordMod_seven_three
-- name    : Erdos274.PrimeOrder.ordMod_seven_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:29:34.52742+00:00
-- url     : https://prove2.me/theorems/f8119ced-b364-4588-b3c8-708287d22afd
-- title:
--   Prime Order: ord Mod seven three
-- statement:
--   The Prime Order construction uses the ord Mod seven three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L382-L383
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L382-L383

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

theorem Erdos274.PrimeOrder.ordMod_seven_three : ordMod 7 3 = 6 := by sorry
