-- Prove2me | Theorems.hex_df.hex_70.Thm_Erdos274_orbitLabel_smul
-- name    : Erdos274.orbitLabel_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:42:39.00275+00:00
-- url     : https://prove2.me/theorems/df700f1a-8a07-51fd-93eb-a22898ba4490
-- title:
--   Erdos274: orbit Label smul
-- statement:
--   Where stabilisers lie in `L`, the label is `H`-equivariant.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L170-L188
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L170-L188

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

theorem Erdos274.orbitLabel_smul {ω : Ω} (hc : H ⊓ stabilizer G (orbitBase H ω) ≤ L) (x : H) :
    orbitLabel H L (x • ω) = (x : H ⧸ L.subgroupOf H) * orbitLabel H L ω := by sorry
