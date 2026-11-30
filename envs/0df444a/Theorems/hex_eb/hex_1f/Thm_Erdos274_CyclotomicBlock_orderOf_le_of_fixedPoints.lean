-- Prove2me | Theorems.hex_eb.hex_1f.Thm_Erdos274_CyclotomicBlock_orderOf_le_of_fixedPoints
-- name    : Erdos274.CyclotomicBlock.orderOf_le_of_fixedPoints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:08.263384+00:00
-- url     : https://prove2.me/theorems/eb1f066b-7f75-4d67-9a64-d528a41cc8bf
-- title:
--   Cyclotomic Block: order Of le of fixed Points
-- statement:
--   **A `p`-group acting nontrivially on a group of order `q^c` forces
--   `ord_p q ≤ c`.**
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CyclotomicBlock.lean#L61-L90
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CyclotomicBlock.lean#L61-L90

module
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Field.ZMod
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.CyclotomicBlock
open MulAction
open scoped Pointwise
universe u

theorem Erdos274.CyclotomicBlock.orderOf_le_of_fixedPoints {p q c : ℕ} [hp : Fact p.Prime] (hq : q.Prime)
    (hpq : p ≠ q) {P A : Type*} [Group P] [Group A] [Finite A]
    [MulDistribMulAction P A]
    (hP : IsPGroup p P) (hA : Nat.card A = q ^ c) (hnt : ∃ (x : P) (a : A), x • a ≠ a) :
    orderOf (q : ZMod p) ≤ c := by sorry
