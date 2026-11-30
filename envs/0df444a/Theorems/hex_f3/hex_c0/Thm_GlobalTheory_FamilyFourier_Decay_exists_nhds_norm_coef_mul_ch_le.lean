-- Prove2me | Theorems.hex_f3.hex_c0.Thm_GlobalTheory_FamilyFourier_Decay_exists_nhds_norm_coef_mul_ch_le
-- name    : GlobalTheory.FamilyFourier.Decay.exists_nhds_norm_coef_mul_ch_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:51:14.115994+00:00
-- url     : https://prove2.me/theorems/f3c04aca-f727-45a0-a8cc-388f9d641df1
-- title:
--   Decay: exists nhds norm coef mul ch le
-- statement:
--   The Decay construction uses the exists nhds norm coef mul ch le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoefficientExponentialDecayLocal.lean#L35-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoefficientExponentialDecayLocal.lean#L35-L103

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_04.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormLeTsumOfCubeFourierCoeffLe
import Definitions.hex_43.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientExponentialDecayLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FamilyFourier GlobalTheory.FamilyFourier.Decay

theorem GlobalTheory.FamilyFourier.Decay.exists_nhds_norm_coef_mul_ch_le {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (h : Pt E g → ℂ) (hU : IsOpen U)
    (hd : DifferentiableOn ℂ h (cov U g))
    (hp : ∀ P ∈ cov U g, ∀ i : Fin g, h (P.1, P.2 + Pi.single i 1) = h P)
    (b₀ : E) (hb₀ : b₀ ∈ U) (z₀ : Fin g → ℂ) :
    ∃ t ∈ nhds ((b₀, z₀) : Pt E g), ∃ C : ℝ, ∀ n : Fin g → ℤ, ∀ P ∈ t,
      ‖coef h n P.1 * ch n P.2‖ ≤ C * Real.exp (-(2 * π * ∑ i, |(n i : ℝ)|)) := by sorry
