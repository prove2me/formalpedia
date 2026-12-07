-- Prove2me | Theorems.hex_e3.hex_93.Thm_GlobalTheory_CompanionTheory_RealTateConv_integrableOn_abs_rpow
-- name    : GlobalTheory.CompanionTheory.RealTateConv.integrableOn_abs_rpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:12.195292+00:00
-- url     : https://prove2.me/theorems/e393c628-d4e3-55fe-b2d8-83473979e249
-- title:
--   Real Tate Conv: integrable On abs rpow
-- statement:
--   The Real Tate Conv construction uses the integrable On abs rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanTateIntegral.lean#L42-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanTateIntegral.lean#L42-L54

import Mathlib
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_30.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Ad3 Set Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTateConv

theorem GlobalTheory.CompanionTheory.RealTateConv.integrableOn_abs_rpow {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun x : ℝ => |x| ^ r) (Icc (-1) 1) volume := by sorry
