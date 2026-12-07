-- Prove2me | Theorems.hex_fb.hex_53.Thm_GlobalTheory_CompanionTheory_Parseval_fz_decay_in_A
-- name    : GlobalTheory.CompanionTheory.Parseval.fz_decay_in_A
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:39.210663+00:00
-- url     : https://prove2.me/theorems/fb5328fa-83ca-5f26-8d75-3da7c6b61253
-- title:
--   Parseval: fz decay in A
-- statement:
--   The Parseval construction uses the fz decay in A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLeNormCatRight.lean#L25-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLeNormCatRight.lean#L25-L78

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeNormCatRight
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval

theorem GlobalTheory.CompanionTheory.Parseval.fz_decay_in_A : ∀ (Φ : Ad3.LR.Sw) (N : ℕ), ∃ C : ℝ, ∀ (A : Ad3.LR.M22) (ξ : Fin 2 → ℝ),
    (1 + ‖A‖) ^ N * ‖GlobalTheory.CompanionTheory.Parseval.fz Φ A ξ‖ ≤ C := by sorry
