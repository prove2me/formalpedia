-- Prove2me | Theorems.hex_de.hex_58.Thm_Erdos274_exactCovering_sum_natCard_parts
-- name    : Erdos274.exactCovering_sum_natCard_parts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:45.738152+00:00
-- url     : https://prove2.me/theorems/de58750d-b48e-5b29-9794-18c88ca96749
-- title:
--   Erdos274: exact Covering sum nat Card parts
-- statement:
--   In a finite exact cover, the subgroup orders add up to the order of the ambient group.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Counting/Volume.lean#L86-L97
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Counting/Volume.lean#L86-L97

module
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_c0.hex_56.Def_Erdos274_ExactCovering_Fibers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]
variable {ι : Type v} [Fintype ι]

theorem Erdos274.exactCovering_sum_natCard_parts (P : Group.ExactCovering G ι) :
    ∑ i, Nat.card (P.parts i) = Nat.card G := by sorry
