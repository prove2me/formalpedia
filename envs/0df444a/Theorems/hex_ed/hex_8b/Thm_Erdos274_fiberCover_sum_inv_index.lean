-- Prove2me | Theorems.hex_ed.hex_8b.Thm_Erdos274_fiberCover_sum_inv_index
-- name    : Erdos274.fiberCover_sum_inv_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:08.658065+00:00
-- url     : https://prove2.me/theorems/ed8b6c57-6273-582c-af79-35ec41e09dcd
-- title:
--   Erdos274: fiber Cover sum inv index
-- statement:
--   The subgroup-intersection indices in every subgroup-coset fiber have reciprocal sum one.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Counting/Volume.lean#L157-L161
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Counting/Volume.lean#L157-L161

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

theorem Erdos274.fiberCover_sum_inv_index {G : Type u} [Group G]
    {ι : Type v} [Fintype ι] (P : Group.ExactCovering G ι)
    (N : Subgroup G) (x : G) :
    ∑ i : P.FiberIndex N x, ((P.fiberPart (x := x) N i).index : ℚ)⁻¹ = 1 := by sorry
