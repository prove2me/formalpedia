-- Prove2me | Theorems.hex_e6.hex_57.Thm_Erdos274_PrimeOrder_ordMod_pos_of_mem
-- name    : Erdos274.PrimeOrder.ordMod_pos_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:56:40.812306+00:00
-- url     : https://prove2.me/theorems/e657225d-322f-5c91-884c-c78635153c54
-- title:
--   Prime Order: ord Mod pos of mem
-- statement:
--   The Prime Order construction uses the ord Mod pos of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L106-L112
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L106-L112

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

theorem Erdos274.PrimeOrder.ordMod_pos_of_mem {p q : ℕ} (hp : p.Prime) (hq : q ∈ p.primesBelow) :
    0 < ordMod p q := by sorry
