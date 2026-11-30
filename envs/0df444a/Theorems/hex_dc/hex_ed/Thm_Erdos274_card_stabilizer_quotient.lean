-- Prove2me | Theorems.hex_dc.hex_ed.Thm_Erdos274_card_stabilizer_quotient
-- name    : Erdos274.card_stabilizer_quotient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:58.710804+00:00
-- url     : https://prove2.me/theorems/dceda6ed-3838-562d-a3f3-0d9fd1478069
-- title:
--   Erdos274: card stabilizer quotient
-- statement:
--   In `G ⧸ X` every point stabiliser has the order of `X`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L498-L504
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L498-L504

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]

theorem Erdos274.card_stabilizer_quotient [Finite G] (X : Subgroup G) (x : G ⧸ X) :
    Nat.card (stabilizer G x) = Nat.card X := by sorry
