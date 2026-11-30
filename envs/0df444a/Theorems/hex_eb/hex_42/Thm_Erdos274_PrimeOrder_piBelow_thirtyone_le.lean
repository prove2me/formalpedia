-- Prove2me | Theorems.hex_eb.hex_42.Thm_Erdos274_PrimeOrder_piBelow_thirtyone_le
-- name    : Erdos274.PrimeOrder.piBelow_thirtyone_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:11.780684+00:00
-- url     : https://prove2.me/theorems/eb42ebca-9261-4162-824b-bc6f93ecaec1
-- title:
--   Prime Order: pi Below thirtyone le
-- statement:
--   The Prime Order construction uses the pi Below thirtyone le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L679-L680
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L679-L680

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

theorem Erdos274.PrimeOrder.piBelow_thirtyone_le : piBelow 31 ≤ 317 / 50 := by sorry
