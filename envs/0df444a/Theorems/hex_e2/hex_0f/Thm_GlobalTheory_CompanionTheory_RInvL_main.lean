-- Prove2me | Theorems.hex_e2.hex_0f.Thm_GlobalTheory_CompanionTheory_RInvL_main
-- name    : GlobalTheory.CompanionTheory.RInvL.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:54:20.485595+00:00
-- url     : https://prove2.me/theorems/e20fa787-272b-56a5-bb63-d7b6d3bbd4b3
-- title:
--   RInv L: main
-- statement:
--   The RInv L construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaIntegralRightTranslateInvariant.lean#L115-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaIntegralRightTranslateInvariant.lean#L115-L131

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Definitions.hex_19.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariant
import Theorems.hex_c5.hex_1f.Thm_GlobalTheory_CompanionTheory_IwaHaar_main
import Theorems.hex_47.hex_60.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section

theorem GlobalTheory.CompanionTheory.RInvL.main : ForS fun F _ _ _ _ _ _ ψ => ∀ f : GL (Fin 2) F → ENNReal, Measurable f →
    (∀ x h, f (uni2 x * h) = f h) →
    ∀ g : GL (Fin 2) F, ∫⁻ p, ENNReal.ofReal (wR p) * f (hI p * g) ∂mIw ψ =
      ∫⁻ p, ENNReal.ofReal (wR p) * f (hI p) ∂mIw ψ := by sorry
