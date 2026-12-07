-- Prove2me | Theorems.hex_f0.hex_6d.Thm_GlobalTheory_CompanionTheory_RealWeil_Pw0
-- name    : GlobalTheory.CompanionTheory.RealWeil.Pw0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:11:40.249695+00:00
-- url     : https://prove2.me/theorems/f06d3b5a-86e3-5eb4-bf3d-b008cb39b419
-- title:
--   Real Weil: Pw0
-- statement:
--   The Real Weil construction uses the Pw0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L520-L546
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L520-L546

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

theorem GlobalTheory.CompanionTheory.RealWeil.Pw0 {a b d : ℝ} (had : a * d = 1) (Φ : ℂ → ℂ) (z : ℂ) :
    rWR 0 d (-a) (-b) Φ z = rWR 0 1 (-1) 0 (rWR a b 0 d Φ) z := by sorry
