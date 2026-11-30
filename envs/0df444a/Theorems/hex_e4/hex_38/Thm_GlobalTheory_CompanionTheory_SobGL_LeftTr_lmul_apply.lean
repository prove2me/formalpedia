-- Prove2me | Theorems.hex_e4.hex_38.Thm_GlobalTheory_CompanionTheory_SobGL_LeftTr_lmul_apply
-- name    : GlobalTheory.CompanionTheory.SobGL.LeftTr.lmul_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:20:02.516629+00:00
-- url     : https://prove2.me/theorems/e438a2eb-d047-5f26-93ce-905f5321203f
-- title:
--   Left Tr: lmul apply
-- statement:
--   The Left Tr construction uses the lmul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftTranslateRightDerivative.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftTranslateRightDerivative.lean#L27-L27

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_44.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftTranslateRightDerivative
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.LeftTr
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SobGL.LeftTr.lmul_apply (x y : Mat n) : lmul x y = x * y := by sorry
