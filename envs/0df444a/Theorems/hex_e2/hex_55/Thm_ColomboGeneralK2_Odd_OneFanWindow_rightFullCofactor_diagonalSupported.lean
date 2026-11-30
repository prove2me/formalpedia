-- Prove2me | Theorems.hex_e2.hex_55.Thm_ColomboGeneralK2_Odd_OneFanWindow_rightFullCofactor_diagonalSupported
-- name    : ColomboGeneralK2.Odd.OneFanWindow.rightFullCofactor_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:47.813601+00:00
-- url     : https://prove2.me/theorems/e25525c5-6295-5114-b6fc-109ed86f2d5c
-- title:
--   One Fan Window: right Full Cofactor diagonal Supported
-- statement:
--   The right cofactor window is diagonally supported.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L881-L899
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L881-L899

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.OneFanWindow.rightFullCofactor_diagonalSupported (D : TwoFanData m) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (rightFullCofactorWindow D).rows (rightFullCofactorWindow D).cols := by sorry
