-- Prove2me | Theorems.hex_f7.hex_1a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_ann_core_0e4a190a6acb
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_ann_core_0e4a190a6acb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:48:10.202799+00:00
-- url     : https://prove2.me/theorems/f71a36bf-75ca-575f-84b4-fe678dad360d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test ann core 0e4a190a6acb: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test ann core 0e4a190a6acb
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test ann core 0e4a190a6acb construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test ann core 0e4a190a6acb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicAnnihilatorBoxProduct.lean#L49-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicAnnihilatorBoxProduct.lean#L49-L112

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
import Definitions.hex_b6.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CharEqOneOfNear
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_02.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicAnnihilatorBoxProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test
open scoped TensorProduct ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_ann_core_0e4a190a6acb {K : Type} [CommRing K] [TopologicalSpace K] [T2Space K] [MeasurableSpace K] [MeasurableAdd K]
    (μ : Measure K) (p : K → ℂ) (hadd : ∀ x y, p (x + y) = p x * p y)
    (hSD : SelfDual μ (fun s t => p (s * t)))
    (U A B : AddSubgroup K) (hUc : IsCompact (U : Set K)) (hUo : IsOpen (U : Set K))
    (hUm : MeasurableSet (U : Set K)) (hAm : MeasurableSet (A : Set K)) (hAf : μ (A : Set K) ≠ ⊤)
    (hA : ∀ y, y ∈ A ↔ ∀ s ∈ U, p (s * y) = 1)
    (hB : ∀ z, z ∈ B ↔ ∀ s ∈ A, p (s * z) = 1) :
    B = U ∧ (μ (U : Set K)).toReal * (μ (A : Set K)).toReal = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«ann_core» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_ann_core_0e4a190a6acb
