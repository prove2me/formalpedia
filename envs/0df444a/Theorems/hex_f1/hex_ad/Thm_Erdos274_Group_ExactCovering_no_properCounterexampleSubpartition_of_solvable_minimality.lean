-- Prove2me | Theorems.hex_f1.hex_ad.Thm_Erdos274_Group_ExactCovering_no_properCounterexampleSubpartition_of_solvable_minimality
-- name    : Erdos274.Group.ExactCovering.no_properCounterexampleSubpartition_of_solvable_minimality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:27.422619+00:00
-- url     : https://prove2.me/theorems/f1ad0236-06da-5da5-bbf0-1393382d4996
-- title:
--   Exact Covering: no proper Counterexample Subpartition of solvable minimality
-- statement:
--   A least-order solvable distinct-index counterexample cannot contain the
--   formal proper-subpartition endpoint above.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Minimality.lean#L93-L119
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Minimality.lean#L93-L119

module
public import Definitions.hex_b3.hex_39.Def_Erdos274_Statements
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Definitions.hex_a1.hex_46.Def_Erdos274_KnownCases_Solvable_Minimality
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
universe u v
open Erdos274.Group Erdos274.Group.ExactCovering
variable {G : Type u} [Group G] [Finite G]
variable {ι : Type v} [Fintype ι]
variable [Group.IsSolvable G]

theorem Erdos274.Group.ExactCovering.no_properCounterexampleSubpartition_of_solvable_minimality
    (P : Group.ExactCovering G ι)
    (hinjective : Function.Injective fun i ↦ (P.parts i).index)
    (hminimal :
      AllFiniteSolvableGroupsBelowSatisfyHerzogSchonheim.{u, v} (Nat.card G)) :
    ¬ P.HasProperCounterexampleSubpartition := by sorry
