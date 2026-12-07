-- Prove2me | Theorems.hex_e8.hex_bf.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_kr_pt
-- name    : GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.kr_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:30.135172+00:00
-- url     : https://prove2.me/theorems/e8bfbe9f-eaf7-5b35-8520-367a46c33692
-- title:
--   Rankin Selberg Torus Integrals: kr pt
-- statement:
--   The Rankin Selberg Torus Integrals construction uses the kr pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L397-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L397-L430

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_af.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open Ad3 Ad3.R
open scoped ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.kr_pt (ν c : Fˣ →* ℂˣ) (hν : IsUnit1 ν) (s : ℂ) (u₁ u₃ : Fˣ) (y₁ y₃ : F) :
    ((ν u₁ : ℂˣ) : ℂ) * conj ((ν u₃ : ℂˣ) : ℂ) * chF c⁻¹ (-s) (y₃ * ((u₃⁻¹ : Fˣ) : F) - y₁ * ((u₁⁻¹ : Fˣ) : F)) =
      Kr ν c s ![(u₁ : F), y₁] ![0, 1] ![(u₃ : F), y₃] * mp u₁ 1 * mp u₃ 1 := by sorry
