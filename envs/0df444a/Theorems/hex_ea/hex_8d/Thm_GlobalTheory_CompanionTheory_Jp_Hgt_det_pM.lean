-- Prove2me | Theorems.hex_ea.hex_8d.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_det_pM
-- name    : GlobalTheory.CompanionTheory.Jp.Hgt.det_pM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:53:16.642074+00:00
-- url     : https://prove2.me/theorems/ea8d8ede-dd3c-50e6-90ec-e800ba5c5ab8
-- title:
--   Hgt: det p M
-- statement:
--   The Hgt construction uses the det p M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L192-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L192-L198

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

theorem GlobalTheory.CompanionTheory.Jp.Hgt.det_pM (a d : GL (Fin n) L) (b : Matrix (Fin n) (Fin n) L) :
    Matrix.GeneralLinearGroup.det (pM a d b) =
      Matrix.GeneralLinearGroup.det a * Matrix.GeneralLinearGroup.det d := by sorry
