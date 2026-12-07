-- Prove2me | Theorems.hex_f1.hex_5f.Thm_GlobalTheory_CompanionTheory_RealWeil_Pw_common
-- name    : GlobalTheory.CompanionTheory.RealWeil.Pw_common
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:46.955618+00:00
-- url     : https://prove2.me/theorems/f15fa11a-92bb-5087-8b27-69ce8885c515
-- title:
--   Real Weil: Pw common
-- statement:
--   The Real Weil construction uses the Pw common property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L481-L518
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L481-L518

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

theorem GlobalTheory.CompanionTheory.RealWeil.Pw_common (a b d : ℝ) {c : ℝ} (hc : c ≠ 0) (Φ : ℂ → ℂ) (z : ℂ) :
    rWR 0 1 (-1) 0 (rWR a b c d Φ) z = (c : ℂ) * ∫ v, ee (a * c * Complex.normSq v + 2 * (conj (((-c : ℝ) : ℂ) * z) * v).re) *
      Fr (fun u => ee (d / c * Complex.normSq u) * Φ u) v ∂volC := by sorry
