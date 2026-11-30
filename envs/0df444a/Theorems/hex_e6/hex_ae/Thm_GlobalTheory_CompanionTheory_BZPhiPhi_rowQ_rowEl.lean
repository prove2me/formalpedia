-- Prove2me | Theorems.hex_e6.hex_ae.Thm_GlobalTheory_CompanionTheory_BZPhiPhi_rowQ_rowEl
-- name    : GlobalTheory.CompanionTheory.BZPhiPhi.rowQ_rowEl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:59:03.261839+00:00
-- url     : https://prove2.me/theorems/e6aeb842-aa2f-54cf-8c18-b85cdd5c9d85
-- title:
--   BZPhi Phi: row Q row El
-- statement:
--   The BZPhi Phi construction uses the row Q row El property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulInvMemQOfRowQEq.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulInvMemQOfRowQEq.lean#L58-L62

import Mathlib
import Definitions.hex_8d.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMatMir
import Definitions.hex_92.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulInvMemQOfRowQEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPhi
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZPhiPhi.rowQ_rowEl (n : ℕ) (r : Fin (n + 1) → k) (h : (rowMat n r).det ≠ 0) :
    rowQ k n (rowEl n r h) = r := by sorry
