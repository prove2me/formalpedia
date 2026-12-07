-- Prove2me | Theorems.hex_f6.hex_17.Thm_GlobalTheory_CompanionTheory_PerUThree_integral_inv_neg
-- name    : GlobalTheory.CompanionTheory.PerUThree.integral_inv_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:19.255718+00:00
-- url     : https://prove2.me/theorems/f6171a26-f2c2-5261-a0e5-ff66df5baecc
-- title:
--   Per UThree: integral inv neg
-- statement:
--   The Per UThree construction uses the integral inv neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodUnipotentThirdPart.lean#L13-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodUnipotentThirdPart.lean#L13-L49

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_d3.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentThirdPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open scoped FourierTransform SchwartzMap RealInnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUThree

theorem GlobalTheory.CompanionTheory.PerUThree.integral_inv_neg (G : ℝ → ℂ) :
    ∫ x : ℝ, ((|x|⁻¹ : ℝ) : ℂ) * G x = ∫ r : ℝ, ((|r|⁻¹ : ℝ) : ℂ) * G (-r⁻¹) := by sorry
