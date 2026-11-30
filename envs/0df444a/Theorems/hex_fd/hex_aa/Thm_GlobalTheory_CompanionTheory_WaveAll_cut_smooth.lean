-- Prove2me | Theorems.hex_fd.hex_aa.Thm_GlobalTheory_CompanionTheory_WaveAll_cut_smooth
-- name    : GlobalTheory.CompanionTheory.WaveAll.cut_smooth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:29:27.842777+00:00
-- url     : https://prove2.me/theorems/fdaac815-dac8-568c-8f90-a6cd822ba8e8
-- title:
--   Wave All: cut smooth
-- statement:
--   The Wave All construction uses the cut smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L161-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L161-L163

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveAll
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WaveAll.cut_smooth (hL : LgFacts) (R : ℝ) : ContDiffOn ℝ ∞ (cut R : Mat n → ℝ) (GLs n) := by sorry
