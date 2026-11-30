-- Prove2me | Theorems.hex_fa.hex_c9.Thm_GlobalTheory_CompanionTheory_SobGL_Expand_contDiff_entry
-- name    : GlobalTheory.CompanionTheory.SobGL.Expand.contDiff_entry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:05:00.215167+00:00
-- url     : https://prove2.me/theorems/fac9db2f-ea42-5bfa-9898-3c01f17259b4
-- title:
--   Expand: cont Diff entry
-- statement:
--   The Expand construction uses the cont Diff entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeAsRightWords.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeAsRightWords.lean#L34-L35

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeAsRightWords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.Expand
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SobGL.Expand.contDiff_entry (i j : Fin n) : ContDiff ℝ ∞ (fun y : Mat n => y i j) := by sorry
