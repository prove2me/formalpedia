-- Prove2me | Theorems.hex_fa.hex_7f.Thm_Erdos274_exactCovering_nontrivial_of_one_lt_card
-- name    : Erdos274.exactCovering_nontrivial_of_one_lt_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:19.731369+00:00
-- url     : https://prove2.me/theorems/fa7f7425-e437-55d1-aaf6-5259c1431fe0
-- title:
--   Erdos274: exact Covering nontrivial of one lt card
-- statement:
--   More than one nonempty, pairwise-disjoint cell forces the ambient group to be nontrivial.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L123-L135
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L123-L135

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]

theorem Erdos274.exactCovering_nontrivial_of_one_lt_card
    (P : Group.ExactCovering G ι) (hι : 1 < Fintype.card ι) : Nontrivial G := by sorry
