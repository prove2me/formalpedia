-- Prove2me | Theorems.hex_f6.hex_d3.Thm_V7_Stage4AboveTwoFinalTrial_dual_queried_at
-- name    : V7.Stage4AboveTwoFinalTrial.dual_queried_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:35:14.969275+00:00
-- url     : https://prove2.me/theorems/f6d38d7f-d6d3-5763-afa5-84a8215e7bd7
-- title:
--   Stage4 Above Two Final Trial: dual queried at
-- statement:
--   The Stage4 Above Two Final Trial construction uses the dual queried at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Trajectory.lean#L238-L242
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Trajectory.lean#L238-L242

import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Definitions.hex_6b.hex_b2.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory
import Theorems.hex_42.hex_29.Thm_V7_Stage3BelowTwoS3F_dual_queried_at

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial

theorem V7.Stage4AboveTwoFinalTrial.dual_queried_at (p eta : ℝ) (n : ℕ) (oracle : PairOracle d)
    (k : ℕ) (hk : k ≤ n) :
    QueriedAt (dualTrace p eta n oracle) k (dualQ p eta n oracle k) := by sorry
