-- Prove2me | Theorems.hex_fa.hex_60.Thm_V7_Stage3BelowTwoS3F_weight_sub_increment_sq
-- name    : V7.Stage3BelowTwoS3F.weight_sub_increment_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:54:26.927016+00:00
-- url     : https://prove2.me/theorems/fa607761-bf07-4041-9a79-989fd730b111
-- title:
--   Stage3 Below Two S3 F: weight sub increment sq
-- statement:
--   The Stage3 Below Two S3 F construction uses the weight sub increment sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Coefficients.lean#L72-L76
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Coefficients.lean#L72-L76

import Definitions.hex_9a.hex_df.Def_V7_Proofs_Stage3BelowTwoResumeS3E_GuardScaling
import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.weight_sub_increment_sq {n k : ℕ} (hk : k < n) :
    weight n k - (increment n k) ^ (2 : ℕ) = ((4 : ℝ) * k + 3) / 16 := by sorry
