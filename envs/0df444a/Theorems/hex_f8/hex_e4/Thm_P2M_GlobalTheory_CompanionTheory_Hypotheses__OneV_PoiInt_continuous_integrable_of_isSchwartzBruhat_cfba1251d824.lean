-- Prove2me | Theorems.hex_f8.hex_e4.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiInt_continuous_integrable_of_isSchwartzBruhat_cfba1251d824
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiInt_continuous_integrable_of_isSchwartzBruhat_cfba1251d824
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:31:29.273899+00:00
-- url     : https://prove2.me/theorems/f8e47746-ccda-5d15-8946-f771bf6391b7
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Poi Int continuous integrable of is Schwartz Bruhat cfba1251d824: P2 M Global Theory Companion Theory Hypotheses  One V Poi Int continuous integra
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Poi Int continuous integrable of is Schwartz Bruhat cfba1251d824 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Poi Int continuous integrable of is Schwartz Bruhat cfba1251d824 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousIntegrableOfIsSchwartzBruhat.lean#L15-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousIntegrableOfIsSchwartzBruhat.lean#L15-L41

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_2f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralSelfDualEqAdelicFourier
import Definitions.hex_e1.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousIntegrableOfIsSchwartzBruhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.PoiInt
open GlobalTheory.CompanionTheory.Hypotheses₂.OneV.FouCoord GroundTheory.Automorphic.GJMatrix
open scoped NNReal

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiInt_continuous_integrable_of_isSchwartzBruhat_cfba1251d824 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (dx : Measure (Fin 1 → Fin M → AF F ⊗[F] E)), dx.IsAddHaarMeasure → ∀ Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ, IsSchwartzBruhat Φ → Continuous Φ ∧ Integrable Φ dx := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«PoiInt».«continuous_integrable_of_isSchwartzBruhat» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiInt_continuous_integrable_of_isSchwartzBruhat_cfba1251d824
