-- Prove2me | Theorems.hex_eb.hex_28.Thm_Erdos274_relIndex_eq_of_not_le
-- name    : Erdos274.relIndex_eq_of_not_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:19:23.096158+00:00
-- url     : https://prove2.me/theorems/eb28e2a8-a3c5-5830-8496-6df7bb0333cf
-- title:
--   Erdos274: rel Index eq of not le
-- statement:
--   The Erdos274 construction uses the rel Index eq of not le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L207-L210
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L207-L210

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
variable {H L : Subgroup G} [hN : (L.subgroupOf H).Normal]

theorem Erdos274.relIndex_eq_of_not_le (hq : (L.relIndex H).Prime) {A : Subgroup G} (hAH : A ≤ H)
    (h : ¬ A ≤ L) : L.relIndex A = L.relIndex H := by sorry
