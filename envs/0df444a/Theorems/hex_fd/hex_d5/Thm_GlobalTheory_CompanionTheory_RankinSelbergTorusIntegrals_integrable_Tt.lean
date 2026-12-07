-- Prove2me | Theorems.hex_fd.hex_d5.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_integrable_Tt
-- name    : GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.integrable_Tt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:16.107088+00:00
-- url     : https://prove2.me/theorems/fdd51641-ce0a-5fb1-a887-ad82d0b68f9b
-- title:
--   Rankin Selberg Torus Integrals: integrable Tt
-- statement:
--   The Rankin Selberg Torus Integrals construction uses the integrable Tt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L455-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L455-L490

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

theorem GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.integrable_Tt {ψ : AddChar F Circle} (hψ : IsStd ψ) {ν c : Fˣ →* ℂˣ} (hν : IsUnit1 ν) (hc : IsUnit1 c)
    {s : ℂ} (hs : Strip s) {φ₁ φ₃ : (Fin 2 → F) → ℂ} (hφ₁ : SB φ₁) (hφ₃ : SB φ₃) :
    Integrable (Tt ψ ν c s φ₁ φ₃) ((multHaar F).prod ((multHaar F).prod (multHaar F))) := by sorry
