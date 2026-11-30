-- Prove2me | Theorems.hex_f0.hex_88.Thm_O3_stage9Theta_succ_le
-- name    : O3.stage9Theta_succ_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:27:56.617742+00:00
-- url     : https://prove2.me/theorems/f088b08e-152c-5701-8668-f978bd9e51ce
-- title:
--   O3: stage9 Theta succ le
-- statement:
--   Adjacent theta coefficients decrease with their source index.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L101-L120
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L101-L120

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
open O3

theorem O3.stage9Theta_succ_le {n i : ℕ} (hin : i < n) :
    stage9Theta n (i + 1) ≤ stage9Theta n i := by sorry
