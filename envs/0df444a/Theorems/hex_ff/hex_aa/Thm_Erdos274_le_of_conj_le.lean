-- Prove2me | Theorems.hex_ff.hex_aa.Thm_Erdos274_le_of_conj_le
-- name    : Erdos274.le_of_conj_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:49.405804+00:00
-- url     : https://prove2.me/theorems/ffaa262f-b3df-5499-ada9-a23d13b6812b
-- title:
--   Erdos274: le of conj le
-- statement:
--   A subgroup all of whose `y`-conjugates (`y ∈ H`) lie in `L ◁ H` lies in
--   `L`: transport of "`≤ L`" along conjugation inside `H`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L97-L104
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L97-L104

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

theorem Erdos274.le_of_conj_le {H L A : Subgroup G} (hLH : L ≤ H)
    (hN : (L.subgroupOf H).Normal) {y : G} (hy : y ∈ H)
    (h : ∀ s ∈ A, y * s * y⁻¹ ∈ L) : A ≤ L := by sorry
