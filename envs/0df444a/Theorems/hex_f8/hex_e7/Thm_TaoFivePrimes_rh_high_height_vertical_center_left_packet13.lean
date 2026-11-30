-- Prove2me | Theorems.hex_f8.hex_e7.Thm_TaoFivePrimes_rh_high_height_vertical_center_left_packet13
-- name    : TaoFivePrimes.rh_high_height_vertical_center_left_packet13
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T09:07:49.695749+00:00
-- url     : https://prove2.me/theorems/f8e7e581-b256-4b00-b2ef-7aa44bb57c7e
-- title:
--   TaoFivePrimes.rh_high_height_vertical_center_left_packet13
-- statement:
--   Exact ordinary-kernel evaluation of one32-frequency packet of55 normalized center Taylor coefficients. No approximation, sign, winding, zero count or RH assertion.
-- source:
--   Platt DOI10.1090/mcom/3198. Attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_99.hex_75.Def_TaoFivePrimes_RHHighVerticalCenterLeft

theorem TaoFivePrimes.rh_high_height_vertical_center_left_packet13 :
 RHHighVerticalCenter.packet ⟨0,by decide⟩ 13=((RHHighVerticalCenterLeft.rows[13]?).getD []) := by sorry
