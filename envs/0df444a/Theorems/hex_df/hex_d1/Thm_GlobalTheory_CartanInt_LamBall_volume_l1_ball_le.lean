-- Prove2me | Theorems.hex_df.hex_d1.Thm_GlobalTheory_CartanInt_LamBall_volume_l1_ball_le
-- name    : GlobalTheory.CartanInt.LamBall.volume_l1_ball_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:31:31.970512+00:00
-- url     : https://prove2.me/theorems/dfd10380-297c-5ed7-b019-01d694f2e637
-- title:
--   Lam Ball: volume l1 ball le
-- statement:
--   The Lam Ball construction uses the volume l1 ball le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LamBallULe.lean#L31-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LamBallULe.lean#L31-L81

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

theorem GlobalTheory.CartanInt.LamBall.volume_l1_ball_le {ι : Type} [Fintype ι] (a : ℕ) (ha : Fintype.card ι = a ^ 2) (r : ℝ)
    (hr : 0 < r) : (volume : Measure (ι → ℂ)) {z | ∑ i, ‖z i‖ < 2 * r} ≤
      ENNReal.ofReal ((18 / 5 * r / (a : ℝ)) ^ (a ^ 2)) ^ 2 := by sorry
