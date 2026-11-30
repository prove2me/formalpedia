-- Prove2me | Theorems.hex_e9.hex_83.Thm_Erdos274_SevenJoin_W_up_heads_nonUniv_le
-- name    : Erdos274.SevenJoin.W_up_heads_nonUniv_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:01.704034+00:00
-- url     : https://prove2.me/theorems/e9833021-535e-4bb7-a15a-3285a9d81c06
-- title:
--   Seven Join: W up heads non Univ le
-- statement:
--   **Lemma O over the non-universal parts**: `W(U) ≤ Π·ν`, where `U` is the
--   up-set of their heads and `ν = ∑ 1/[G : Hⱼ]` over them.  A part meeting a
--   non-universal shadow is non-universal, so the fibre count stays inside.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L179-L190
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L179-L190

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G) [F.Normal]
  {ι : Type*} {q : ι → ℕ}
variable (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
include hq hqi

theorem Erdos274.SevenJoin.W_up_heads_nonUniv_le [Fintype ι] [Group.IsSolvable G]
    (hsm : Smooth q (Nat.card G)) :
    W (ratio q) (up ((((nonUniv C F).image (head C F)).image (vec q) : Finset (ι → ℕ)) :
      Set (ι → ℕ))) ≤
        (PiN q : ℝ≥0∞) * ((∑ j ∈ nonUniv C F, ((C.parts j).index : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by sorry
