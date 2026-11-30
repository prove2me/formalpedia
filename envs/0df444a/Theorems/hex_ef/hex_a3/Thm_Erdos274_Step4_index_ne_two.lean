-- Prove2me | Theorems.hex_ef.hex_a3.Thm_Erdos274_Step4_index_ne_two
-- name    : Erdos274.Step4.index_ne_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:39.634804+00:00
-- url     : https://prove2.me/theorems/efa3afc8-df4f-5450-a9c6-19232633b176
-- title:
--   Step4: index ne two
-- statement:
--   **No part of index `2`** in a least counterexample (GS 2011 Lemma 2.3):
--   the other parts partition the index-2 subgroup, with half the indices.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SmallPrimes.lean#L56-L123
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SmallPrimes.lean#L56-L123

module
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_a1.hex_46.Def_Erdos274_KnownCases_Solvable_Minimality
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Lean.Elab.Tactic.Omega
public import Definitions.hex_25.hex_fb.Def_Erdos274_KnownCases_Solvable_SmallPrimes
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4
open QuotientShadow SevenJoin ExpWeight ApexCharging DivisorWeight PrimeOrder
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] {κ : Type v} [Fintype κ]

theorem Erdos274.Step4.index_ne_two [Finite G] [Group.IsSolvable G] (C : Group.ExactCovering G κ)
    (hinj : Function.Injective fun i ↦ (C.parts i).index)
    (hmin : AllFiniteSolvableGroupsBelowSatisfyHerzogSchonheim.{u, v} (Nat.card G))
    (i : κ) : (C.parts i).index ≠ 2 := by sorry
