-- Prove2me | Theorems.hex_ec.hex_9d.Thm_Erdos274_PrimeOrder_sOrd_le_rangeBound
-- name    : Erdos274.PrimeOrder.sOrd_le_rangeBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:46.185406+00:00
-- url     : https://prove2.me/theorems/ec9d032a-8ea7-4856-bf7c-9fcc0e279a5b
-- title:
--   Prime Order: s Ord le range Bound
-- statement:
--   `S_p ≤ rangeBound a b` for every prime `p` in `[a, b]`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L272-L274
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L272-L274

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

theorem Erdos274.PrimeOrder.sOrd_le_rangeBound {a b p : ℕ} (hp : p.Prime) (hap : a ≤ p) (hpb : p ≤ b) :
    sOrd p ≤ rangeBound a b := by sorry
