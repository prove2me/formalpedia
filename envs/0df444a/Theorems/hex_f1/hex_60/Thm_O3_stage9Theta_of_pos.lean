-- Prove2me | Theorems.hex_f1.hex_60.Thm_O3_stage9Theta_of_pos
-- name    : O3.stage9Theta_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:45.064849+00:00
-- url     : https://prove2.me/theorems/f160c053-d1ee-4944-89f0-83440c38c618
-- title:
--   O3: stage9 Theta of pos
-- statement:
--   The O3 construction uses the stage9 Theta of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L24-L26
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L24-L26

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
open O3

theorem O3.stage9Theta_of_pos {n i : ℕ} (hi : 0 < i) :
    stage9Theta n i = ogmgThetaTail (n - i) := by sorry
