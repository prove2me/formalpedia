-- Prove2me | Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
-- name    : V7.Stage3BelowTwoS3F.dualR_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:13:24.052895+00:00
-- url     : https://prove2.me/theorems/fcc67398-6c9d-5bed-ba50-27beb7d10420
-- title:
--   Stage3 Below Two S3 F: dual R zero
-- statement:
--   The Stage3 Below Two S3 F construction uses the dual R zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/DualTrajectory.lean#L32-L33
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/DualTrajectory.lean#L32-L33

import Definitions.hex_ca.hex_35.Def_V7_Proofs_Stage3BelowTwoS3F_PrimalTrajectory
import Definitions.hex_7f.hex_7f.Def_V7_Proofs_Stage3BelowTwoS3F_DualTrajectory
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.dualR_zero (p : ℝ) (n : ℕ) (oracle : PairOracle d) :
    dualR p n oracle 0 = -(coeffB n n n) • oracle.gradient 0 := by sorry
