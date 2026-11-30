-- Prove2me | Theorems.hex_f4.hex_80.Thm_HumanVerification_CauchyCrofton_isClosed_edge
-- name    : HumanVerification.CauchyCrofton.isClosed_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:56:03.589776+00:00
-- url     : https://prove2.me/theorems/f480a19f-1b84-480b-81cb-0c9436b097e9
-- title:
--   Cauchy Crofton: is Closed edge
-- statement:
--   Every edge is a closed set.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonHausdorff.lean#L34-L36
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonHausdorff.lean#L34-L36

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}

theorem HumanVerification.CauchyCrofton.isClosed_edge (j : ℤ) : IsClosed (edge K A j) := by sorry
