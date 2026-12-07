-- Prove2me | Theorems.hex_ea.hex_97.Thm_GlobalTheory_CompanionTheory_SecToC_normSq_det
-- name    : GlobalTheory.CompanionTheory.SecToC.normSq_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:06:22.782032+00:00
-- url     : https://prove2.me/theorems/ea973a81-bb47-5bc2-a68c-e9ba8190227c
-- title:
--   Sec To C: norm Sq det
-- statement:
--   The Sec To C construction uses the norm Sq det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L46-L47

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_b0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecToC
open Ad3.K.LC Ad3.K.LC.B

theorem GlobalTheory.CompanionTheory.SecToC.normSq_det (z : ℂ) : Algebra.norm ℝ z = ‖z‖ ^ 2 := by sorry
