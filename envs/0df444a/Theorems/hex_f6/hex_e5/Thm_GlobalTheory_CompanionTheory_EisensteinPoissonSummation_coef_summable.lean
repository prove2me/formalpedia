-- Prove2me | Theorems.hex_f6.hex_e5.Thm_GlobalTheory_CompanionTheory_EisensteinPoissonSummation_coef_summable
-- name    : GlobalTheory.CompanionTheory.EisensteinPoissonSummation.coef_summable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:32.674286+00:00
-- url     : https://prove2.me/theorems/f6e50c4f-cde7-5e70-86bb-c82efb543793
-- title:
--   Eisenstein Poisson Summation: coef summable
-- statement:
--   The Eisenstein Poisson Summation construction uses the coef summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCuspZeroFourierExpansion.lean#L73-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCuspZeroFourierExpansion.lean#L73-L92

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_b2.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCuspZeroFourierExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open Complex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisensteinPoissonSummation

theorem GlobalTheory.CompanionTheory.EisensteinPoissonSummation.coef_summable (M : ℕ) [NeZero M] (c : DirichletCharacter ℂ M) (s : ℂ) (hs : 2 < s.re) :
    Summable fun d : ℕ => ‖c (d : ZMod M) * (d : ℂ) ^ (-(s + 1))‖ * (d : ℝ) ^ 2 := by sorry
