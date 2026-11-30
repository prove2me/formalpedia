-- Prove2me | Theorems.hex_e7.hex_32.Thm_HumanVerification_CauchyCrofton_ne_zero_of_mem_edge
-- name    : HumanVerification.CauchyCrofton.ne_zero_of_mem_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:31:34.254853+00:00
-- url     : https://prove2.me/theorems/e7327356-4b70-5148-a59c-02d7a3000477
-- title:
--   Cauchy Crofton: ne zero of mem edge
-- statement:
--   Every point of an edge is nonzero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L664-L669
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L664-L669

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}

theorem HumanVerification.CauchyCrofton.ne_zero_of_mem_edge (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {j : ℤ} {x : Point2} (hx : x ∈ edge K A j) : x ≠ 0 := by sorry
