-- Prove2me | Theorems.hex_db.hex_aa.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_kernelHessian_quadratic_nonneg
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.kernelHessian_quadratic_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:32:04.567344+00:00
-- url     : https://prove2.me/theorems/dbaa5e43-e8f5-4289-9d91-661350c1ee5f
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: kernel Hessian quadratic nonneg
-- statement:
--   Positive semidefiniteness of the concrete Hessian.  Convexity makes the
--   first derivative along every affine line monotone; differentiating that
--   monotone scalar function gives the Hessian quadratic form.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelHessianStructure.lean#L29-L77
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelHessianStructure.lean#L29-L77

import Definitions.hex_1a.hex_1c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ConditionalSmoothness
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Definitions.hex_c9.hex_80.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelHessianStructure
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AGlobalC2

theorem V7.Stage5AboveTwoLowerS5A2Envelope.kernelHessian_quadratic_nonneg {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r)
    {d : ℕ} (x e : Point d) :
    0 ≤ O3.pairing e (kernelHessian r theta x e) := by sorry
