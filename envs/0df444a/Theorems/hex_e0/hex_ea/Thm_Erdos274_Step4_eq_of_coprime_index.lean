-- Prove2me | Theorems.hex_e0.hex_ea.Thm_Erdos274_Step4_eq_of_coprime_index
-- name    : Erdos274.Step4.eq_of_coprime_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:51.367529+00:00
-- url     : https://prove2.me/theorems/e0ea1491-7a58-4398-bec5-d1063dad13c1
-- title:
--   Step4: eq of coprime index
-- statement:
--   **Coprime indices meet** (M–S Lemma 2.2): two parts with coprime indices
--   are the same part.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SmallPrimes.lean#L34-L50
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SmallPrimes.lean#L34-L50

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

theorem Erdos274.Step4.eq_of_coprime_index [Finite G] (C : Group.ExactCovering G κ) {i j : κ}
    (h : Nat.Coprime (C.parts i).index (C.parts j).index) : i = j := by sorry
