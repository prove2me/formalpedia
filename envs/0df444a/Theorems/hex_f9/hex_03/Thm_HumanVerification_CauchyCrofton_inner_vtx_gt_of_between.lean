-- Prove2me | Theorems.hex_f9.hex_03.Thm_HumanVerification_CauchyCrofton_inner_vtx_gt_of_between
-- name    : HumanVerification.CauchyCrofton.inner_vtx_gt_of_between
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:39:43.691935+00:00
-- url     : https://prove2.me/theorems/f903fa1a-03b0-5215-bda8-db64b83023ef
-- title:
--   Cauchy Crofton: inner vtx gt of between
-- statement:
--   Strict form of `inner_vtx_ge_of_between`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L280-L287
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L280-L287

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}

theorem HumanVerification.CauchyCrofton.inner_vtx_gt_of_between (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {n : Point2} {s : ℝ} (hs : 0 < s) {j i k : ℤ} (hji : j < i) (hik : i < k)
    (hspread : A.θ k - A.θ j ≤ Real.pi)
    (hj : s ≤ (inner ℝ (vtx K A j) n : ℝ)) (hk : s < (inner ℝ (vtx K A k) n : ℝ)) :
    s < (inner ℝ (vtx K A i) n : ℝ) := by sorry
