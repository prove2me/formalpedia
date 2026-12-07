-- Prove2me | Theorems.hex_f2.hex_ce.Thm_GlobalTheory_CompanionTheory_WmFE_integral_mulR_eps
-- name    : GlobalTheory.CompanionTheory.WmFE.integral_mulR_eps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:03.643186+00:00
-- url     : https://prove2.me/theorems/f2ce27d8-0646-5a01-87f7-91c9940178fb
-- title:
--   Wm FE: integral mul R eps
-- statement:
--   The Wm FE construction uses the integral mul R eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealLocalFunctionalEquation.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealLocalFunctionalEquation.lean#L65-L69

import Mathlib
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_ec.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealLocalFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Set
open Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WmFE

theorem GlobalTheory.CompanionTheory.WmFE.integral_mulR_eps (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (f : ℝ → ℂ) (hf : ∀ x, ε * x < 0 → f x = 0) :
    ∫ a : ℝˣ, f a ∂mulR = ∫ x in Ioi (0 : ℝ), (x : ℂ)⁻¹ * f (ε * x) := by sorry
