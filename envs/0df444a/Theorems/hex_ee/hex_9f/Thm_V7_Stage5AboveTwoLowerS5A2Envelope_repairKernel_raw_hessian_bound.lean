-- Prove2me | Theorems.hex_ee.hex_9f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_raw_hessian_bound
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_raw_hessian_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:08:56.961658+00:00
-- url     : https://prove2.me/theorems/ee9f6d1e-2312-4575-beb0-4fe0c4fa2210
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: repair Kernel raw hessian bound
-- statement:
--   The exact raw Hessian formula exported by the construction.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/Construction.lean#L79-L88
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/Construction.lean#L79-L88

import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AGlobalC2
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_raw_hessian_bound {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    ∀ x e,
      pairing e ((repairKernel p d).hessian x e) ≤
        4 * repairTheta p d * (kernelR0 p d - 1) *
          (lpNorm (kernelR0 p d) x) ^ (2 * repairTheta p d - 2) *
          (lpNorm (kernelR0 p d) e) ^ (2 : ℕ) := by sorry
