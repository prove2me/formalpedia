-- Prove2me | Theorems.hex_ee.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_Top_form_top_succ_eq_sum_pk
-- name    : GlobalTheory.CompanionTheory.Ar.Top.form_top_succ_eq_sum_pk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:18:20.796509+00:00
-- url     : https://prove2.me/theorems/ee5225a9-f5a3-4e15-9544-e293c59fe37b
-- title:
--   Top: form top succ eq sum pk
-- statement:
--   The Top construction uses the form top succ eq sum pk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/HomogeneousPowerSumDecomposition.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/HomogeneousPowerSumDecomposition.lean#L9-L10

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_b4.hex_2f.Def_Development_WeilBound_CoreStatements_FlagImmersions_DecompositionPowerSumsTopDegree
import Definitions.hex_f6.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HomogeneousPowerSumDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top

theorem GlobalTheory.CompanionTheory.Ar.Top.form_top_succ_eq_sum_pk : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (F : RP Ψ N), 2 ≤ N → F.IsHomogeneous (dimFl Ψ N + 1) → ∃ Q : Ψ → ℕ → RP Ψ N, (∀ τ k, 1 ≤ k → k ≤ N → (Q τ k).IsHomogeneous (dimFl Ψ N + 1 - k)) ∧ F = ∑ τ, ∑ k ∈ Finset.Icc 1 N, pk τ k * Q τ k := by sorry
