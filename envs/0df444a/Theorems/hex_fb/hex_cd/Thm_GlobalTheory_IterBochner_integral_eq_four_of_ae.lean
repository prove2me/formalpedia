-- Prove2me | Theorems.hex_fb.hex_cd.Thm_GlobalTheory_IterBochner_integral_eq_four_of_ae
-- name    : GlobalTheory.IterBochner.integral_eq_four_of_ae
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:07:29.492046+00:00
-- url     : https://prove2.me/theorems/fbcd4dbd-9393-5df5-8ff6-8aa14789b332
-- title:
--   Iter Bochner: integral eq four of ae
-- statement:
--   The Iter Bochner construction uses the integral eq four of ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L36-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L36-L55

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IterBochner

theorem GlobalTheory.IterBochner.integral_eq_four_of_ae {X : Type} [MeasurableSpace X] (μ : Measure X) (G : X → ℂ)
    (P₁ P₂ P₃ P₄ N : X → ENNReal) (h₁ : Measurable P₁) (h₂ : Measurable P₂) (h₃ : Measurable P₃) (h₄ : Measurable P₄)
    (l₁ : P₁ ≤ N) (l₂ : P₂ ≤ N) (l₃ : P₃ ≤ N) (l₄ : P₄ ≤ N) (hN : ∫⁻ x, N x ∂μ < ⊤)
    (hG : ∀ᵐ x ∂μ, G x = (((P₁ x).toReal - (P₂ x).toReal : ℝ) : ℂ) + (((P₃ x).toReal - (P₄ x).toReal : ℝ) : ℂ) * Complex.I) :
    ∫ x, G x ∂μ = (((∫⁻ x, P₁ x ∂μ).toReal - (∫⁻ x, P₂ x ∂μ).toReal : ℝ) : ℂ) +
      (((∫⁻ x, P₃ x ∂μ).toReal - (∫⁻ x, P₄ x ∂μ).toReal : ℝ) : ℂ) * Complex.I := by sorry
