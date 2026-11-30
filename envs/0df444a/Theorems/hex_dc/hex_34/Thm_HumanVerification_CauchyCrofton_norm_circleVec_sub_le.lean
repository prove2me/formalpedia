-- Prove2me | Theorems.hex_dc.hex_34.Thm_HumanVerification_CauchyCrofton_norm_circleVec_sub_le
-- name    : HumanVerification.CauchyCrofton.norm_circleVec_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:56:50.036821+00:00
-- url     : https://prove2.me/theorems/dc34974d-beba-59f7-9425-0d53efd64757
-- title:
--   Cauchy Crofton: norm circle Vec sub le
-- statement:
--   The circle parametrization is `1`-Lipschitz.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L181-L198
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L181-L198

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.norm_circleVec_sub_le (a b : ℝ) : ‖circleVec a - circleVec b‖ ≤ |a - b| := by sorry
