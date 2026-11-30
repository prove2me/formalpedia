-- Prove2me | Theorems.hex_e3.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_exists_chart_le_4b6068eb4816
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_exists_chart_le_4b6068eb4816
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:09.186076+00:00
-- url     : https://prove2.me/theorems/e341dac3-45ee-53ba-8dc6-661269a37fd8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound exists chart le 4b6068eb4816: P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound exists chart le 4b6068eb4816
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound exists chart le 4b6068eb4816 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound exists chart le 4b6068eb4816 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L51-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L51-L60

import Mathlib
import Definitions.hex_d6.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelTorsionBound
import Definitions.hex_d9.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelTorsionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RelTorsionBound
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]
omit [Fintype K] [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_exists_chart_le_4b6068eb4816 (N : ℕ) (μ : (Σ k, ι k) → ℕ)
    (h : ∀ k, Fintype.card (ι k) * N < ∑ i, μ ⟨k, i⟩) : ∃ c : ∀ k, ι k, ∀ k, N ≤ μ ⟨k, c k⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RelTorsionBound».«exists_chart_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_exists_chart_le_4b6068eb4816
