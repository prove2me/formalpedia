-- Prove2me | Theorems.hex_f5.hex_26.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_det_tauM
-- name    : GlobalTheory.CompanionTheory.Jp.Hgt.det_tauM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:53:27.629528+00:00
-- url     : https://prove2.me/theorems/f5269573-bc73-5855-8d8e-c091c825a310
-- title:
--   Hgt: det tau M
-- statement:
--   The Hgt construction uses the det tau M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L200-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L200-L205

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
variable {L : Type} [Field L]

theorem GlobalTheory.CompanionTheory.Jp.Hgt.det_tauM (w : Lˣ) : Matrix.GeneralLinearGroup.det (tauM (n := n) w) = w ^ n := by sorry
