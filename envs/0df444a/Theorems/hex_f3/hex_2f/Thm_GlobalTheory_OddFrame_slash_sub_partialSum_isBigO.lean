-- Prove2me | Theorems.hex_f3.hex_2f.Thm_GlobalTheory_OddFrame_slash_sub_partialSum_isBigO
-- name    : GlobalTheory.OddFrame.slash_sub_partialSum_isBigO
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:57:56.992853+00:00
-- url     : https://prove2.me/theorems/f32f7f73-8600-5ab7-8a73-47e55dd6d854
-- title:
--   Odd Frame: slash sub partial Sum is Big O
-- statement:
--   The Odd Frame construction uses the slash sub partial Sum is Big O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashSubQExpansionPartialSumIsBigO.lean#L9-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashSubQExpansionPartialSumIsBigO.lean#L9-L35

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_d9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashSubQExpansionPartialSumIsBigO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame

theorem GlobalTheory.OddFrame.slash_sub_partialSum_isBigO : ∀ (M : ℕ) (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ), 0 < M →
    CongruenceSubgroup.Gamma M ≤ Γ → IsMF Γ k f → ∀ x : SL(2, ℤ),
    (fun τ : ℍ => (f ∣[k] x) τ - ∑ n ∈ Finset.range M, co M k f x n * Function.Periodic.qParam (M : ℝ) (τ : ℂ) ^ n)
      =O[atImInfty] fun τ : ℍ => Real.exp (-2 * Real.pi * τ.im) := by sorry
