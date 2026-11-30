-- Prove2me | Theorems.hex_f7.hex_25.Thm_HumanVerification_CauchyCrofton_inner_rot
-- name    : HumanVerification.CauchyCrofton.inner_rot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:30:23.131286+00:00
-- url     : https://prove2.me/theorems/f72518e1-21b1-531d-b3a9-c3a145ad68e3
-- title:
--   Cauchy Crofton: inner rot
-- statement:
--   The Cauchy Crofton construction uses the inner rot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L34-L36
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L34-L36

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.inner_rot (x y : Point2) : (inner ℝ y (rot x) : ℝ) = cross x y := by sorry
