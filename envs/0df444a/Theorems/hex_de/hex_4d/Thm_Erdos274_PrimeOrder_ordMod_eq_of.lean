-- Prove2me | Theorems.hex_de.hex_4d.Thm_Erdos274_PrimeOrder_ordMod_eq_of
-- name    : Erdos274.PrimeOrder.ordMod_eq_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:55:02.479318+00:00
-- url     : https://prove2.me/theorems/de4dc059-d304-4dd7-b7f8-e6d3c8a4e5e7
-- title:
--   Prime Order: ord Mod eq of
-- statement:
--   `ord_p q = k`, in the form `decide` discharges for literal `p`, `q`, `k`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L115-L117
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L115-L117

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

theorem Erdos274.PrimeOrder.ordMod_eq_of {p q k : ℕ} (hk : 0 < k) (h1 : (q : ZMod p) ^ k = 1)
    (h2 : ∀ m, m < k → 0 < m → (q : ZMod p) ^ m ≠ 1) : ordMod p q = k := by sorry
