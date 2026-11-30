-- Prove2me | Theorems.hex_e0.hex_52.Thm_GlobalTheory_DefDoubling_exists_coeff
-- name    : GlobalTheory.DefDoubling.exists_coeff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:35:44.554217+00:00
-- url     : https://prove2.me/theorems/e05240e4-1ebc-5aac-927b-26f901ebef47
-- title:
--   Def Doubling: exists coeff
-- statement:
--   The Def Doubling construction uses the exists coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L184-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L184-L215

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
import Theorems.hex_ad.hex_88.Thm_GlobalTheory_LatticeLocalGlobal_exists_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefDoubling
open MeasureTheory Filter Topology Set GlobalTheory.Eis GlobalTheory.Cont GlobalTheory.Doubling GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {Γ K : Subgroup G} [Countable Γ]
open Classical

theorem GlobalTheory.DefDoubling.exists_coeff (hK : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (A : Finset G)
    (hcov : ∀ x, ∃ a ∈ A, ∃ γ ∈ Γ, ∃ k ∈ K, x = γ * a * k) {ι : Type} [Fintype ι] (c : ι → G → ℂ)
    (hc : ∀ j, Continuous (c j)) :
    ∃ C : G → ι → G → ℂ, (∀ a j, Measurable (C a j)) ∧ (∃ M : ℝ, ∀ a j x, ‖C a j x‖ ≤ M) ∧
      ∀ x, ∃ a ∈ A, ∃ γ ∈ Γ, ∃ k ∈ K, x = γ * a * k ∧ ∀ a' j, C a' j x = if a' = a then c j k else 0 := by sorry
