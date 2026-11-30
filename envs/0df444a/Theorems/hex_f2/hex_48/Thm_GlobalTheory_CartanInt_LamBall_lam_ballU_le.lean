-- Prove2me | Theorems.hex_f2.hex_48.Thm_GlobalTheory_CartanInt_LamBall_lam_ballU_le
-- name    : GlobalTheory.CartanInt.LamBall.lam_ballU_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:31:31.185392+00:00
-- url     : https://prove2.me/theorems/f24849ef-f27b-58c0-b994-cc360c203d54
-- title:
--   Lam Ball: lam ball U le
-- statement:
--   The Lam Ball construction uses the lam ball U le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LamBallULe.lean#L83-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LamBallULe.lean#L83-L156

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LamBallULe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CartanInt GlobalTheory.CartanInt.LamBall
open Formalism.BasicNotions Matrix MeasureTheory

theorem GlobalTheory.CartanInt.LamBall.lam_ballU_le (p q : ℕ) (lam : Measure (lieU p q)) (h : IsOmegaLeb lam) (r : ℝ) (hr : 0 < r) :
    lam (ballU p q r) ≤ ENNReal.ofReal ((18 / 5 * r / ((p + q : ℕ) : ℝ)) ^ ((p + q) ^ 2)) := by sorry
