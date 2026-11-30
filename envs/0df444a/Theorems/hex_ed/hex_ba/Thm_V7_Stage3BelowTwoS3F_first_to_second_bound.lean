-- Prove2me | Theorems.hex_ed.hex_ba.Thm_V7_Stage3BelowTwoS3F_first_to_second_bound
-- name    : V7.Stage3BelowTwoS3F.first_to_second_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:46:49.890804+00:00
-- url     : https://prove2.me/theorems/edbaca9e-1aef-5bb1-b265-231a811c308d
-- title:
--   Stage3 Below Two S3 F: first to second bound
-- statement:
--   The Stage3 Below Two S3 F construction uses the first to second bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Bounds.lean#L21-L40
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Bounds.lean#L21-L40

import Definitions.hex_84.hex_0c.Def_V7_Proofs_Stage3BelowTwoS3F_Contract
import Definitions.hex_3d.hex_d9.Def_V7_Proofs_Stage3BelowTwoS3F_Bounds
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.first_to_second_bound (hp : 1 < p) (heps : 0 < eps)
    (hM : 0 < M) (hD : 0 < D)
    (hkappa : 1 ≤ M * D / eps) :
    4 * Real.sqrt (M * D / ((p - 1) * eps)) + 2 ≤
      (4 / Real.sqrt (p - 1) + 2) * Real.sqrt (M * D / eps) := by sorry
