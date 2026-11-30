-- Prove2me | Theorems.hex_dd.hex_c3.Thm_Erdos274_Chamber_orderOf_two_ne_zero
-- name    : Erdos274.Chamber.orderOf_two_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:01.533243+00:00
-- url     : https://prove2.me/theorems/ddc36d63-4847-41f0-a41b-c68835262e0c
-- title:
--   Chamber: order Of two ne zero
-- statement:
--   The Chamber construction uses the order Of two ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L155-L157
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L155-L157

module
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Chamber
open QuotientShadow SevenJoin
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)

theorem Erdos274.Chamber.orderOf_two_ne_zero : orderOf (2 : ZMod 7) ≠ 0 := by sorry
