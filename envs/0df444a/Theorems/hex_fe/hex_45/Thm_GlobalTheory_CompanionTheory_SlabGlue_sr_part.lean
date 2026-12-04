-- Prove2me | Theorems.hex_fe.hex_45.Thm_GlobalTheory_CompanionTheory_SlabGlue_sr_part
-- name    : GlobalTheory.CompanionTheory.SlabGlue.sr_part
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:21:14.95604+00:00
-- url     : https://prove2.me/theorems/fe45da0a-dbdf-5317-9786-2f0ed22922de
-- title:
--   Slab Glue: sr part
-- statement:
--   The Slab Glue construction uses the sr part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SetLIntegralLeOfBound.lean#L49-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SetLIntegralLeOfBound.lean#L49-L64

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_56.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SlabGlue
open PositivityTheory.Rg.Rs.An

theorem GlobalTheory.CompanionTheory.SlabGlue.sr_part {n : ℕ} (c : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    sr (part n c) ((j : ℕ) + 1) = c j := by sorry
