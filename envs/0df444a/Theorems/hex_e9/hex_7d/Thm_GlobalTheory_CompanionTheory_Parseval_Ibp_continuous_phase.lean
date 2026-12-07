-- Prove2me | Theorems.hex_e9.hex_7d.Thm_GlobalTheory_CompanionTheory_Parseval_Ibp_continuous_phase
-- name    : GlobalTheory.CompanionTheory.Parseval.Ibp.continuous_phase
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:13:21.233581+00:00
-- url     : https://prove2.me/theorems/e97d5f49-e05e-5a14-9419-3d84608e1656
-- title:
--   Ibp: continuous phase
-- statement:
--   The Ibp construction uses the continuous phase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCatPhase.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCatPhase.lean#L59-L61

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_b8.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCatPhase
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.Ibp
open Ad3 Ad3.LR

theorem GlobalTheory.CompanionTheory.Parseval.Ibp.continuous_phase (ξ : Fin 2 → ℝ) : Continuous (phase ξ) := by sorry
