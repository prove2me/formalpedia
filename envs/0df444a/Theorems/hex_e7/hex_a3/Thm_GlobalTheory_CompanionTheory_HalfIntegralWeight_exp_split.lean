-- Prove2me | Theorems.hex_e7.hex_a3.Thm_GlobalTheory_CompanionTheory_HalfIntegralWeight_exp_split
-- name    : GlobalTheory.CompanionTheory.HalfIntegralWeight.exp_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:29.959944+00:00
-- url     : https://prove2.me/theorems/e7a39af0-c9db-5b78-9f80-964e51bd987d
-- title:
--   Half Integral Weight: exp split
-- statement:
--   The Half Integral Weight construction uses the exp split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingOfBound.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingOfBound.lean#L13-L20

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_07.hex_f0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailBis
import Definitions.hex_1a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open MeasureTheory Complex Filter Topology
open scoped ComplexConjugate Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntegralWeight

theorem GlobalTheory.CompanionTheory.HalfIntegralWeight.exp_split (c x y : ℝ) :
    cexp (2 * π * I * c * ((x : ℂ) + y * I)) =
      cexp (((2 * π * c * x : ℝ) : ℂ) * I) * (Real.exp (-(2 * π * c * y)) : ℂ) := by sorry
