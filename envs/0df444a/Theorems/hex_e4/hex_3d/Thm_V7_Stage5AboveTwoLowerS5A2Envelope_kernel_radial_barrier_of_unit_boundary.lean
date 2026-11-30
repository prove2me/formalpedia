-- Prove2me | Theorems.hex_e4.hex_3d.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_kernel_radial_barrier_of_unit_boundary
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.kernel_radial_barrier_of_unit_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:12:59.059265+00:00
-- url     : https://prove2.me/theorems/e43dd48e-d4da-4540-8e79-cb192ff94d75
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: kernel radial barrier of unit boundary
-- statement:
--   Convexity and the frozen strict unit-sphere boundary condition propagate
--   to the all-radii barrier required by compact-ball attainment.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OutsideGradient.lean#L48-L79
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OutsideGradient.lean#L48-L79

import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.kernel_radial_barrier_of_unit_boundary
    (kernel : SmoothingKernelData p d) (hp : 1 ≤ p)
    (hconv : O3.IsConvexObjective kernel.phi)
    (hphi0 : kernel.phi 0 = 0)
    (hboundary : ∀ u, lpNorm p u = 1 → kernel.phi u > lpNorm p u) :
    ∀ u : Point d, 1 ≤ lpNorm p u → lpNorm p u < kernel.phi u := by sorry
