-- Prove2me | Theorems.hex_fd.hex_ca.Thm_Erdos274_PrimeOrder_ordMod_seventeen_thirteen
-- name    : Erdos274.PrimeOrder.ordMod_seventeen_thirteen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:24.677951+00:00
-- url     : https://prove2.me/theorems/fdca2c72-09f2-5142-afa9-7a370fd4f6ea
-- title:
--   Prime Order: ord Mod seventeen thirteen
-- statement:
--   The Prime Order construction uses the ord Mod seventeen thirteen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L493-L494
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L493-L494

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

theorem Erdos274.PrimeOrder.ordMod_seventeen_thirteen : ordMod 17 13 = 4 := by sorry
