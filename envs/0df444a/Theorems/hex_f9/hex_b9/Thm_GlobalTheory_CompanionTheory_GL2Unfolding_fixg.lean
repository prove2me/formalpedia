-- Prove2me | Theorems.hex_f9.hex_b9.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_fixg
-- name    : GlobalTheory.CompanionTheory.GL2Unfolding.fixg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:22:40.559213+00:00
-- url     : https://prove2.me/theorems/f9b9ad08-9fc0-50fd-a3ab-f4ddcbdd82fb
-- title:
--   GL2 Unfolding: fixg
-- statement:
--   The GL2 Unfolding construction uses the fixg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationFirstHypothesis.lean#L95-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationFirstHypothesis.lean#L95-L109

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_be.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariantStatement
import Definitions.hex_b8.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementVectorDecayBoundStatement
import Definitions.hex_79.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerVectorGaugeBoundStatement
import Definitions.hex_ac.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierContinuousBoundedSupportStatement
import Definitions.hex_3b.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OuterZetaIntegrandBoundStatement
import Definitions.hex_bd.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOuterZetaIntegrandStatement
import Definitions.hex_c6.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralEqGroupIntegralStatement
import Definitions.hex_27.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralTranslateInvarianceStatement
import Definitions.hex_66.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralIwasawaMajorantFiniteStatement
import Definitions.hex_5f.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandEqIteratedIntegral
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_51.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaPullback
import Definitions.hex_65.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationFirstHypothesis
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Unfolding
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2Unfolding.fixg (ψ : AddChar F Circle) (hψ : IsStd ψ) {W₀ W' : GL (Fin 2) F → ℂ} {Φ : Matrix (Fin 2) (Fin 3) F → ℂ} (s : ℂ)
    (c₀ : Continuous W₀) (c₁ : Continuous W')
    (cP : Continuous (fun q : Matrix (Fin 2) (Fin 2) F × (Fin 2 → F) => pFT ψ Φ q.1 q.2))
    (h₀ : ∀ x g, W₀ (uni2 x * g) = (ψ x : ℂ) * W₀ g) (h₁ : ∀ x g, W' (uni2 x * g) = (ψ⁻¹ x : ℂ) * W' g)
    (g : GL (Fin 2) F) :
    ∫ p, Aq ψ W₀ W' Φ s (p, g) ∂mIw ψ =
      mp (GeneralLinearGroup.det g) (s + 1 / 2) * Z2 ψ W₀ (tr2 W' g) (pFT ψ Φ g.val) s := by sorry
