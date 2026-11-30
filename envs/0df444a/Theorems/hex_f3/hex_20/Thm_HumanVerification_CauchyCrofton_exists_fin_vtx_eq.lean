-- Prove2me | Theorems.hex_f3.hex_20.Thm_HumanVerification_CauchyCrofton_exists_fin_vtx_eq
-- name    : HumanVerification.CauchyCrofton.exists_fin_vtx_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:32:40.373562+00:00
-- url     : https://prove2.me/theorems/f3209b75-fc22-52fa-9d36-5716efe7d437
-- title:
--   Cauchy Crofton: exists fin vtx eq
-- statement:
--   Every vertex index is equivalent to one in the base window.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L183-L196
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L183-L196

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}

theorem HumanVerification.CauchyCrofton.exists_fin_vtx_eq (k : ℤ) : ∃ i : Fin A.m, vtx K A (i : ℤ) = vtx K A k := by sorry
