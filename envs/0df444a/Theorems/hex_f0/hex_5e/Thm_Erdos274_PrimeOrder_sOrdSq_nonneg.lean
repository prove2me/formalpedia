-- Prove2me | Theorems.hex_f0.hex_5e.Thm_Erdos274_PrimeOrder_sOrdSq_nonneg
-- name    : Erdos274.PrimeOrder.sOrdSq_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:30.032813+00:00
-- url     : https://prove2.me/theorems/f05e2350-5791-520c-b0a6-9c5e4c2508f1
-- title:
--   Prime Order: s Ord Sq nonneg
-- statement:
--   The Prime Order construction uses the s Ord Sq nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L84-L85
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L84-L85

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

theorem Erdos274.PrimeOrder.sOrdSq_nonneg (p : ℕ) : 0 ≤ sOrdSq p := by sorry
