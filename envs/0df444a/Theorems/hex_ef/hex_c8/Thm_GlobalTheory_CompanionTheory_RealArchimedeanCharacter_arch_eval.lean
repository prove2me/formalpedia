-- Prove2me | Theorems.hex_ef.hex_c8.Thm_GlobalTheory_CompanionTheory_RealArchimedeanCharacter_arch_eval
-- name    : GlobalTheory.CompanionTheory.RealArchimedeanCharacter.arch_eval
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:44.448141+00:00
-- url     : https://prove2.me/theorems/efc8bd2a-085c-51a0-a650-472becfff690
-- title:
--   Real Archimedean Character: arch eval
-- statement:
--   The Real Archimedean Character construction uses the arch eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanLocalIntegral.lean#L240-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanLocalIntegral.lean#L240-L263

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_0a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanLocalIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealArchimedeanCharacter
open Ad3 Ad3.R
open RationalIdeles (realEquiv realUnitsEquiv)

theorem GlobalTheory.CompanionTheory.RealArchimedeanCharacter.arch_eval (c : HeckeCharacter ℚ) (δ : Bool) (hc : IsOfFinOrder c)
    (hδ : ∀ w : InfinitePlace ℚ, (c.infiniteComponent w (-1) : ℂ) = if δ then -1 else 1)
    (γ : 𝓢(Fin 2 → mixedEmbedding.mixedSpace ℚ, ℂ)) (hγ : IsGauss γ) (s : ℂ) (hs : 0 < s.re) (κ : KA) :
    archSection c c⁻¹ s γ (AdelicGLn.prodEquiv ℚ 2 κ.1).1 =
      (GodementSection.infChar c (GeneralLinearGroup.det (AdelicGLn.prodEquiv ℚ 2 κ.1).1) : ℂ) *
        Complex.Gammaℝ (2 * s) := by sorry
