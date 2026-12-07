-- Prove2me | Theorems.hex_e8.hex_6c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_psiF_eq_one_of_int_of_vanish_1df9a16e2f81
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_psiF_eq_one_of_int_of_vanish_1df9a16e2f81
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:49:29.796892+00:00
-- url     : https://prove2.me/theorems/e86cb9fa-984c-513d-bcf5-1c190f3b03de
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test psi F eq one of int of vanish 1df9a16e2f81: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test psi F eq one of int of vanis
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test psi F eq one of int of vanish 1df9a16e2f81 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test psi F eq one of int of vanish 1df9a16e2f81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LocalAnnihilatorSelfDualVolume.lean#L14-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LocalAnnihilatorSelfDualVolume.lean#L14-L70

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
import Definitions.hex_b6.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CharEqOneOfNear
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_48.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalAnnihilatorSelfDualVolume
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_psiF_eq_one_of_int_of_vanish_1df9a16e2f81 : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ),
    IsCharAF F ψ → ∃ T : Finset (HeightOneSpectrum (𝓞 F)), ∀ c : Af F,
      (∀ v, c v ∈ v.adicCompletionIntegers F) → (∀ v ∈ T, c v = 0) → psiF ψ c = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«psiF_eq_one_of_int_of_vanish» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_psiF_eq_one_of_int_of_vanish_1df9a16e2f81
