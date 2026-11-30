-- Prove2me | Theorems.hex_f2.hex_73.Thm_Erdos274_PrimeOrder_piBelow_nineteen_le
-- name    : Erdos274.PrimeOrder.piBelow_nineteen_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:54.356567+00:00
-- url     : https://prove2.me/theorems/f2739188-3b23-5bd6-9e6f-63b8364c3926
-- title:
--   Prime Order: pi Below nineteen le
-- statement:
--   The Prime Order construction uses the pi Below nineteen le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L538-L539
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L538-L539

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

theorem Erdos274.PrimeOrder.piBelow_nineteen_le : piBelow 19 ≤ 28 / 5 := by sorry
