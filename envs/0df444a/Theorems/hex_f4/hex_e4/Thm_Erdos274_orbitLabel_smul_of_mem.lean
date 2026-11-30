-- Prove2me | Theorems.hex_f4.hex_e4.Thm_Erdos274_orbitLabel_smul_of_mem
-- name    : Erdos274.orbitLabel_smul_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:43.056308+00:00
-- url     : https://prove2.me/theorems/f4e4f1bf-20ef-454d-b9e5-c48c628063d6
-- title:
--   Erdos274: orbit Label smul of mem
-- statement:
--   The label is constant along `L`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L191-L197
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L191-L197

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
variable (H : Subgroup G)
variable (L : Subgroup G) [hN : (L.subgroupOf H).Normal]
variable {H L}

theorem Erdos274.orbitLabel_smul_of_mem (ω : Ω) (x : H) (hx : (x : G) ∈ L) :
    orbitLabel H L (x • ω) = orbitLabel H L ω := by sorry
