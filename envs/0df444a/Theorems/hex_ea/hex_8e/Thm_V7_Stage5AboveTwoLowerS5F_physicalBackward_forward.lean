-- Prove2me | Theorems.hex_ea.hex_8e.Thm_V7_Stage5AboveTwoLowerS5F_physicalBackward_forward
-- name    : V7.Stage5AboveTwoLowerS5F.physicalBackward_forward
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:34:58.400205+00:00
-- url     : https://prove2.me/theorems/ea8e6b91-c5e8-45ac-bc6c-d6669945e2db
-- title:
--   Stage5 Above Two Lower S5 F: physical Backward forward
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the physical Backward forward property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PhysicalScaling.lean#L19-L25
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PhysicalScaling.lean#L19-L25

import Definitions.hex_3b.hex_b3.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletedTrace
import Definitions.hex_d7.hex_08.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F

theorem V7.Stage5AboveTwoLowerS5F.physicalBackward_forward (x0 : Point d) {R rT : ℝ}
    (hR : 0 < R) (hrT : 0 < rT) (z : Point d) :
    physicalBackward x0 R rT (physicalForward x0 R rT z) = z := by sorry
