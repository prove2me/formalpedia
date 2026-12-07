-- Prove2me | Theorems.hex_f3.hex_2b.Thm_GlobalTheory_CompanionTheory_RealWeil_Pn
-- name    : GlobalTheory.CompanionTheory.RealWeil.Pn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:11:33.332372+00:00
-- url     : https://prove2.me/theorems/f32b1e56-9d68-5023-895b-ac3b9bfc1332
-- title:
--   Real Weil: Pn
-- statement:
--   The Real Weil construction uses the Pn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L433-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L433-L452

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_f2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierTransformMatrixSpaceInvolution
import Definitions.hex_67.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilRepresentationHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Ad3.K Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealWeil
open Filter Topology
open scoped FourierTransform

theorem GlobalTheory.CompanionTheory.RealWeil.Pn (x a b c d : ℝ) (h : a * d - b * c = 1) (Φ : ℂ → ℂ) (z : ℂ) :
    rWR (a + x * c) (b + x * d) c d Φ z = rWR 1 x 0 1 (rWR a b c d Φ) z := by sorry
