-- Prove2me | Theorems.hex_ea.hex_65.Thm_GlobalTheory_CompanionTheory_RealWeil_dil_mem
-- name    : GlobalTheory.CompanionTheory.RealWeil.dil_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:16.438487+00:00
-- url     : https://prove2.me/theorems/ea65bff7-a748-5f20-bdf7-834b3d1e6372
-- title:
--   Real Weil: dil mem
-- statement:
--   The Real Weil construction uses the dil mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L93-L98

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

theorem GlobalTheory.CompanionTheory.RealWeil.dil_mem {s : ℝ} (hs : s ≠ 0) {Φ : ℂ → ℂ} (hΦ : Φ ∈ SchC) : (fun z => Φ ((s : ℂ) * z)) ∈ SchC := by sorry
