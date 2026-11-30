-- Prove2me | Theorems.hex_fe.hex_60.Thm_V7_Stage4AboveTwoFinalTrial_primal_queried_at
-- name    : V7.Stage4AboveTwoFinalTrial.primal_queried_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:32:00.963808+00:00
-- url     : https://prove2.me/theorems/fe606b85-a7ee-5d1b-935d-676d64bf52cf
-- title:
--   Stage4 Above Two Final Trial: primal queried at
-- statement:
--   The Stage4 Above Two Final Trial construction uses the primal queried at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Trajectory.lean#L120-L124
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Trajectory.lean#L120-L124

import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Definitions.hex_6b.hex_b2.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory
import Theorems.hex_8a.hex_83.Thm_V7_Stage3BelowTwoS3F_primal_queried_at

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial

theorem V7.Stage4AboveTwoFinalTrial.primal_queried_at (p eta : ℝ) (n : ℕ) (oracle : PairOracle d)
    (k : ℕ) (hk : k ≤ n) :
    QueriedAt (primalTrace p eta n oracle) k (primalState p eta n oracle k).x := by sorry
