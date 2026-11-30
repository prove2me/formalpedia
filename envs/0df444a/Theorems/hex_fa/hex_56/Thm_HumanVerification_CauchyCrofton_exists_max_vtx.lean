-- Prove2me | Theorems.hex_fa.hex_56.Thm_HumanVerification_CauchyCrofton_exists_max_vtx
-- name    : HumanVerification.CauchyCrofton.exists_max_vtx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:38.947084+00:00
-- url     : https://prove2.me/theorems/fa56f622-0201-5897-a99b-a14503173527
-- title:
--   Cauchy Crofton: exists max vtx
-- statement:
--   There is a vertex maximizing any linear functional.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L110-L120
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L110-L120

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}

theorem HumanVerification.CauchyCrofton.exists_max_vtx (K : Body) (A : AngleSystem) (u : Point2) :
    ∃ j : ℤ, ∀ k : ℤ, (inner ℝ (vtx K A k) u : ℝ) ≤ (inner ℝ (vtx K A j) u : ℝ) := by sorry
