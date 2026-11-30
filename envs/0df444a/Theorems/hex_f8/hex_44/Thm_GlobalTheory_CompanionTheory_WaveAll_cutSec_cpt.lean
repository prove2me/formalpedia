-- Prove2me | Theorems.hex_f8.hex_44.Thm_GlobalTheory_CompanionTheory_WaveAll_cutSec_cpt
-- name    : GlobalTheory.CompanionTheory.WaveAll.cutSec_cpt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:00:39.388706+00:00
-- url     : https://prove2.me/theorems/f844669e-35d9-43ce-977e-1d16a1c39b08
-- title:
--   Wave All: cut Sec cpt
-- statement:
--   The Wave All construction uses the cut Sec cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L184-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L184-L185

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

theorem GlobalTheory.CompanionTheory.WaveAll.cutSec_cpt {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (R : ℝ) (f : Mat n → V) : Cpt (cutSec R f) := by sorry
