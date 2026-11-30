-- Prove2me | Theorems.hex_f7.hex_93.Thm_Erdos274_finiteQuotientCover_cardinalMk_eq_iff
-- name    : Erdos274.finiteQuotientCover_cardinalMk_eq_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:23.184704+00:00
-- url     : https://prove2.me/theorems/f7930565-4b12-5804-b19f-290a02dc1dd8
-- title:
--   Erdos274: finite Quotient Cover cardinal Mk eq iff
-- statement:
--   In the finite case, common-core quotienting preserves equality of part cardinals both ways.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Counting/Volume.lean#L125-L131
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Counting/Volume.lean#L125-L131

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

theorem Erdos274.finiteQuotientCover_cardinalMk_eq_iff
    (P : Group.ExactCovering G ι) (i j : ι) :
    #(P.finiteQuotientCover.parts i) = #(P.finiteQuotientCover.parts j) ↔
      #(P.parts i) = #(P.parts j) := by sorry
