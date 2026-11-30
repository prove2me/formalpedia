-- Prove2me | Theorems.hex_de.hex_92.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamCommon_eq_negOnePow_mul_rightCommon
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamCommon_eq_negOnePow_mul_rightCommon
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:49.502159+00:00
-- url     : https://prove2.me/theorems/de920ffe-8798-4282-8e8a-fcb3755e87f2
-- title:
--   Fan Minor Window: seam Common eq neg One Pow mul right Common
-- statement:
--   Reversing all common right factors contributes exactly their count.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L648-L659
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L648-L659

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamCommon_eq_negOnePow_mul_rightCommon (W : FanMinorWindow D)
    (hq0 : 0 < W.q) (_hq : W.q ≤ m - 1) (y : ℝ) :
    W.seamCommon hq0 y = (-1 : ℝ) ^ (m - W.q - 1) *
      W.seamRightCommon hq0 y := by sorry
