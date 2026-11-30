-- Prove2me | Theorems.hex_dd.hex_4f.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_twentythree
-- name    : Erdos274.PrimeOrder.ordMod_thirtyone_twentythree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:02.843349+00:00
-- url     : https://prove2.me/theorems/dd4fccf7-085b-4ecd-882e-1dfc560881fe
-- title:
--   Prime Order: ord Mod thirtyone twentythree
-- statement:
--   The Prime Order construction uses the ord Mod thirtyone twentythree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L669-L670
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L669-L670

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

theorem Erdos274.PrimeOrder.ordMod_thirtyone_twentythree : ordMod 31 23 = 10 := by sorry
