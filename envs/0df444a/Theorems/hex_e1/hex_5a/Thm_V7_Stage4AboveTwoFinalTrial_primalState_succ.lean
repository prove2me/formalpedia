-- Prove2me | Theorems.hex_e1.hex_5a.Thm_V7_Stage4AboveTwoFinalTrial_primalState_succ
-- name    : V7.Stage4AboveTwoFinalTrial.primalState_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:04:52.883061+00:00
-- url     : https://prove2.me/theorems/e15aea57-79f7-5c78-b6d2-885245ddc6d6
-- title:
--   Stage4 Above Two Final Trial: primal State succ
-- statement:
--   The Stage4 Above Two Final Trial construction uses the primal State succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Trajectory.lean#L59-L68
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Trajectory.lean#L59-L68

import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Definitions.hex_6b.hex_b2.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory
import Theorems.hex_1a.hex_e9.Thm_V7_Stage3BelowTwoS3F_primalState_succ

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial

theorem V7.Stage4AboveTwoFinalTrial.primalState_succ (p eta : ℝ) (n k : ℕ) (oracle : PairOracle d) :
    primalState p eta n oracle (k + 1) =
      let old := primalState p eta n oracle k
      let sNext := old.s - increment p eta n k • oracle.gradient old.x
      let vNext := aboveMirrorMap p sNext
      let xNext :=
        (weight p eta n k / weight p eta n (k + 1)) • old.x +
        (increment p eta n (k + 1) / weight p eta n (k + 1)) • vNext +
        (increment p eta n k / weight p eta n (k + 1)) • (vNext - old.v)
      ⟨sNext, vNext, xNext⟩ := by sorry
