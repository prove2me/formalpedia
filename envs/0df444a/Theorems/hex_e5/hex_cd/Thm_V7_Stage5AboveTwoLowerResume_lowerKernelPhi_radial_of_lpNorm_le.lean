-- Prove2me | Theorems.hex_e5.hex_cd.Thm_V7_Stage5AboveTwoLowerResume_lowerKernelPhi_radial_of_lpNorm_le
-- name    : V7.Stage5AboveTwoLowerResume.lowerKernelPhi_radial_of_lpNorm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:51:18.809317+00:00
-- url     : https://prove2.me/theorems/e5cd46a6-81ac-47f4-980c-2d99aeeba54b
-- title:
--   Stage5 Above Two Lower Resume: lower Kernel Phi radial of lp Norm le
-- statement:
--   The concrete kernel has the required all-radii barrier once the standard
--   finite-dimensional monotonicity `‖u‖_p ≤ ‖u‖_r` for `r ≤ p` is available.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L114-L132
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L114-L132

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLowerResume.lowerKernelPhi_radial_of_lpNorm_le {p r theta : ℝ}
    (hr : r ≠ 0) (htheta : 1 < theta) {d : ℕ}
    (hmono : ∀ u : Point d, lpNorm p u ≤ lpNorm r u) :
    ∀ u : Point d, 1 ≤ lpNorm p u →
      lpNorm p u < lowerKernelPhi r theta u := by sorry
