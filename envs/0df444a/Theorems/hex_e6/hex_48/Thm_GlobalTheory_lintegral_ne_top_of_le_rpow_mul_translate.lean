-- Prove2me | Theorems.hex_e6.hex_48.Thm_GlobalTheory_lintegral_ne_top_of_le_rpow_mul_translate
-- name    : GlobalTheory.lintegral_ne_top_of_le_rpow_mul_translate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:35:34.181937+00:00
-- url     : https://prove2.me/theorems/e6485efd-0904-45bc-9f34-bdcae3e6f6e7
-- title:
--   Global Theory: lintegral ne top of le rpow mul translate
-- statement:
--   The Global Theory construction uses the lintegral ne top of le rpow mul translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCountIntegrableBound.lean#L7-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCountIntegrableBound.lean#L7-L47

import Mathlib
import Definitions.hex_66.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCountIntegrableBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.lintegral_ne_top_of_le_rpow_mul_translate :
    ∀ (G : Type) [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (φ h : G → ℝ≥0∞), Measurable φ →
    ∫⁻ g, φ g ∂μ ≠ ⊤ → ∀ (T : ℕ → Finset G) (c : ℕ) (t : ℝ), (∀ m, 0 < m → (T m).card ≤ m ^ c) → (c : ℝ) + 1 < t →
    (∀ g, ∃ m, 0 < m ∧ ∃ x ∈ T m, h g ≤ (m : ℝ≥0∞) ^ (-t) * φ (x⁻¹ * g)) → ∫⁻ g, h g ∂μ ≠ ⊤ := by sorry
