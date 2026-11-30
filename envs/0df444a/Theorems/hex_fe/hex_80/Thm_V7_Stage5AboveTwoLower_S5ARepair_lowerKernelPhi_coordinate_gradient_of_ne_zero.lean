-- Prove2me | Theorems.hex_fe.hex_80.Thm_V7_Stage5AboveTwoLower_S5ARepair_lowerKernelPhi_coordinate_gradient_of_ne_zero
-- name    : V7.Stage5AboveTwoLower.S5ARepair.lowerKernelPhi_coordinate_gradient_of_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:40:28.257409+00:00
-- url     : https://prove2.me/theorems/fe80ab1d-2cdd-5f5e-b61f-c1f98f6af4be
-- title:
--   S5 ARepair: lower Kernel Phi coordinate gradient of ne zero
-- statement:
--   The S5 ARepair construction uses the lower Kernel Phi coordinate gradient of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelAmbientNonzero.lean#L75-L78
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelAmbientNonzero.lean#L75-L78

import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
import Definitions.hex_f9.hex_d9.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientNonzero
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLower.S5ARepair.lowerKernelPhi_coordinate_gradient_of_ne_zero {r theta : ℝ}
    (hr : 1 < r) (x : Point d) (hx : x ≠ 0) :
    fderiv ℝ (lowerKernelPhi r theta) x = kernelFDeriv r theta x := by sorry
