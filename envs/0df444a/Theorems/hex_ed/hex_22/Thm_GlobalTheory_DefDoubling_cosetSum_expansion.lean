-- Prove2me | Theorems.hex_ed.hex_22.Thm_GlobalTheory_DefDoubling_cosetSum_expansion
-- name    : GlobalTheory.DefDoubling.cosetSum_expansion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:35:51.981622+00:00
-- url     : https://prove2.me/theorems/ed22881f-fea2-575e-b72b-d69194473fb1
-- title:
--   Def Doubling: coset Sum expansion
-- statement:
--   The Def Doubling construction uses the coset Sum expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L139-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L139-L146

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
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
variable {G₂ : Type} [Group G₂] {P Γ₂ K : Subgroup G₂} {ι : Type} [Fintype ι] {kk : ι → G₂} {c : ι → G₂ → ℂ}

theorem GlobalTheory.DefDoubling.cosetSum_expansion {Φ : G₂ → ℂ} (hexp : ∀ g, ∀ k ∈ K, Φ (g * k) = ∑ j, c j k * Φ (g * kk j)) (y : G₂)
    (hconv : ∀ j, CosetConv P Γ₂ Φ (y * kk j)) {k : G₂} (hk : k ∈ K) :
    cosetSum P Γ₂ Φ (y * k) = ∑ j, c j k * cosetSum P Γ₂ Φ (y * kk j) := by sorry
