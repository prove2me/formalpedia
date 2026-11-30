-- Prove2me | Theorems.hex_e6.hex_c9.Thm_Erdos274_PrimeOrder_sOrd_five
-- name    : Erdos274.PrimeOrder.sOrd_five
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:23.274173+00:00
-- url     : https://prove2.me/theorems/e6c9c0bf-e2a3-402e-844c-afbc43b76d74
-- title:
--   Prime Order: s Ord five
-- statement:
--   `S₅ = 1/16 + 1/81 = 97/1296`, exactly the constant of `cePrime_five`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L371-L373
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L371-L373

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

theorem Erdos274.PrimeOrder.sOrd_five : sOrd 5 = 97 / 1296 := by sorry
