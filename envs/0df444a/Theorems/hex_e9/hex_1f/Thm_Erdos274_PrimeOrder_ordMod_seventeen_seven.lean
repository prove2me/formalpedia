-- Prove2me | Theorems.hex_e9.hex_1f.Thm_Erdos274_PrimeOrder_ordMod_seventeen_seven
-- name    : Erdos274.PrimeOrder.ordMod_seventeen_seven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:21.503737+00:00
-- url     : https://prove2.me/theorems/e91f9597-d3a3-445b-8b6c-2ce13cb5ea34
-- title:
--   Prime Order: ord Mod seventeen seven
-- statement:
--   The Prime Order construction uses the ord Mod seventeen seven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L487-L488
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L487-L488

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

theorem Erdos274.PrimeOrder.ordMod_seventeen_seven : ordMod 17 7 = 16 := by sorry
