-- Prove2me | Theorems.hex_fa.hex_a4.Thm_GlobalTheory_CompanionTheory_Parseval_GaussRep_phase_identity
-- name    : GlobalTheory.CompanionTheory.Parseval.GaussRep.phase_identity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:13:02.708696+00:00
-- url     : https://prove2.me/theorems/faa43795-d931-5cd0-9b7a-a57bd6bfea74
-- title:
--   Gauss Rep: phase identity
-- statement:
--   The Gauss Rep construction uses the phase identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AeEqIntegralGau.lean#L127-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AeEqIntegralGau.lean#L127-L137

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_f1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AeEqIntegralGau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.GaussRep

theorem GlobalTheory.CompanionTheory.Parseval.GaussRep.phase_identity (a g : ℂ) (ζ v z₀ z₁ : ℝ) :
    a * psiR (-z₁) * (g * Complex.exp (2 * Real.pi * Complex.I * ((ζ * (z₀ - v) : ℝ) : ℂ))) =
      g * psiR (ζ * v) * (a * Complex.exp (2 * Real.pi * Complex.I * ((ζ * z₀ + z₁ : ℝ) : ℂ))) := by sorry
