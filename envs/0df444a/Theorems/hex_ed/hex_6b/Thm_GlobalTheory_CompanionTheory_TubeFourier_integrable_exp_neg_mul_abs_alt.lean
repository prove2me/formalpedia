-- Prove2me | Theorems.hex_ed.hex_6b.Thm_GlobalTheory_CompanionTheory_TubeFourier_integrable_exp_neg_mul_abs_alt
-- name    : GlobalTheory.CompanionTheory.TubeFourier.integrable_exp_neg_mul_abs_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T12:16:17.201261+00:00
-- url     : https://prove2.me/theorems/ed6b5840-b458-4936-8474-6d91d222bb12
-- title:
--   Tube Fourier: integrable exp neg mul abs alt
-- statement:
--   The Tube Fourier construction uses the integrable exp neg mul abs alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InverseTransformContinuous.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InverseTransformContinuous.lean#L12-L14

import Mathlib
import Definitions.hex_89.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_StripEntire
import Definitions.hex_ff.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussTubeOfTubeGood
import Definitions.hex_1e.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FInt
import Definitions.hex_ef.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseTransformContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology PositivityTheory.RgEis GlobalTheory.CompanionTheory.TubeFourier
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TubeFourier

theorem GlobalTheory.CompanionTheory.TubeFourier.integrable_exp_neg_mul_abs_alt {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-c * |x|)) := by sorry
