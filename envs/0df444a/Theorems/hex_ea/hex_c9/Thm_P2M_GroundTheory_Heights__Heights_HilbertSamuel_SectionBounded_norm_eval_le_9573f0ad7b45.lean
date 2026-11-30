-- Prove2me | Theorems.hex_ea.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_norm_eval_le_9573f0ad7b45
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_norm_eval_le_9573f0ad7b45
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:17:57.567501+00:00
-- url     : https://prove2.me/theorems/eac98aa0-e251-4491-87d8-2012f1d6c77f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded norm eval le 9573f0ad7b45: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded norm eval le 9573f0ad7b45
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded norm eval le 9573f0ad7b45 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded norm eval le 9573f0ad7b45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L214-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L214-L220

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_c6.hex_2e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PSectionBoundedCountable
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_norm_eval_le_9573f0ad7b45 {z : (Σ k, ι k) → ℂ} {c : ∀ k, ι k} (hz : ∀ k i, ‖z ⟨k, i⟩‖ ≤ ‖z ⟨k, c k⟩‖)
    {G : MRing ι} {δ : K → ℕ} (hG : IsMultiHomog G δ) :
    ‖eval z (map (Int.castRingHom ℂ) G)‖ ≤ coeffNorm G * ∏ k, ‖z ⟨k, c k⟩‖ ^ δ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBounded».«norm_eval_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_norm_eval_le_9573f0ad7b45
