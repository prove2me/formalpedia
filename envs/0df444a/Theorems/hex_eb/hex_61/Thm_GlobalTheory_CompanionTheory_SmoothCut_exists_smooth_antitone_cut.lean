-- Prove2me | Theorems.hex_eb.hex_61.Thm_GlobalTheory_CompanionTheory_SmoothCut_exists_smooth_antitone_cut
-- name    : GlobalTheory.CompanionTheory.SmoothCut.exists_smooth_antitone_cut
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:19:29.567133+00:00
-- url     : https://prove2.me/theorems/eb6164d4-c8d4-55ab-bbb3-a45e33774f20
-- title:
--   Smooth Cut: exists smooth antitone cut
-- statement:
--   The Smooth Cut construction uses the exists smooth antitone cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothMonotoneCutoffExists.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothMonotoneCutoffExists.lean#L11-L26

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_96.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothMonotoneCutoffExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothCut

theorem GlobalTheory.CompanionTheory.SmoothCut.exists_smooth_antitone_cut :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, deriv χ x ≤ 0) ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ x, x ≤ 0 → χ x = 1) ∧ ∀ x, 1 ≤ x → χ x = 0 := by sorry
