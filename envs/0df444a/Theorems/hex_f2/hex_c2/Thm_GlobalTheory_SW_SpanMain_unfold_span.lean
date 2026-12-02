-- Prove2me | Theorems.hex_f2.hex_c2.Thm_GlobalTheory_SW_SpanMain_unfold_span
-- name    : GlobalTheory.SW.SpanMain.unfold_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:25:59.50276+00:00
-- url     : https://prove2.me/theorems/f2c2b258-c3a3-50bd-8f08-4ec940b6cf18
-- title:
--   Span Main: unfold span
-- statement:
--   The Span Main construction uses the unfold span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/HermitianThetaSeriesSpanBoundedForms.lean#L22-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/HermitianThetaSeriesSpanBoundedForms.lean#L22-L44

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_0a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussianKernelIntegrableOnThinSlab
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SetIntegralCompOfStable
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodsLactSymplectic
import Definitions.hex_05.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClsAndStab
import Definitions.hex_94.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFamilyInvariantOfFockInner
import Definitions.hex_83.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatticeOperatorCoefficients
import Definitions.hex_e1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFundamentalDomain
import Definitions.hex_3a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernelIdentity
import Definitions.hex_13.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableSetIntegralOfSummableNorm
import Definitions.hex_e9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsOpenFrames
import Definitions.hex_ef.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegrableTsumOfSummableIntegralNorm
import Definitions.hex_c4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSeriesSpanBoundedForms
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.SpanMain

theorem GlobalTheory.SW.SpanMain.unfold_span (Γ I Y A J : Type) [Group Γ] [Countable Γ] [Countable I] [MeasurableSpace Y]
    [MulAction Γ I] [MulAction Γ Y] [Fintype J] (ν : Measure Y) [SFinite ν]
    (hν : ∀ γ : Γ, MeasurePreserving (fun y : Y => γ • y) ν ν) (D : I → Set Y)
    (hD : ∀ i, MeasurableSet (D i)) (hD' : ∀ i, ∀ᵐ y ∂ν, ∃! γ : Γ, γ • y ∈ D (γ • i))
    (S : Set A) (f : A → I → Y → ℂ) (hf : ∀ a ∈ S, ∀ i, Integrable (f a i) ν)
    (hs : ∀ a ∈ S, Summable fun i => ∫ y, ‖f a i y‖ ∂ν) (e : J → A → ℂ) (t : J → I → Y → ℂ)
    (hk : ∀ a ∈ S, ∀ i, ∀ᵐ y ∂ν, ∑' γ : Γ, f a (γ • i) (γ • y) = ∑ j, e j a * t j i y) :
    ∃ (m : ℕ) (k : Fin m → J) (b : Fin m → ℂ), ∀ a ∈ S,
      ∑' i, ∫ y, f a i y ∂ν = ∑ j, b j * e (k j) a := by sorry
